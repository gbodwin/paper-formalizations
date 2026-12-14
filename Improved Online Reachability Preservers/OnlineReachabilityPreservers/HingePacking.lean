import OnlineReachabilityPreservers.HingeFinish

/-! Select vertex incidences first and path incidences second. Both
certificates are on the original system. No tests depend on the selections. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M : ℕ} {Ω Λ T S : Type*} [Fintype Ω] [Fintype Λ] [Nonempty Ω] [Nonempty Λ]
  [Fintype T] [Fintype S] {q u : Fin n → ℕ} {r w : Fin p → ℕ}
  {c : ∀ v, Ω → Fin (q v)} {b : ∀ i, Λ → Fin (r i)}
  {rows : Fin p → List (Fin n)} {R : Fin n → Fin n → Prop} {P : Fin p → Fin p → Prop}
  {F : T → List (Step (Fin n) (Fin p))} {j : T → Fin n} {x : T → Fin p}
  {G : S → List (Step (Fin p) (Fin n))} {l : S → Fin p} {y : S → Fin n}

theorem packing (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n < M) (long : 8*p < M) (total : mass rows = M)
    (vroom : 50*(∑ v, q v) ≤ 63*n) (proom : 50*(∑ i, r i) ≤ 63*p)
    (vf : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ q v*(4*M/n))
    (pf : ∀ i, (rows i).length ≤ r i*(4*M/p))
    (vc : Balanced c u) (pc : Balanced b w)
    (vr : Refines R c) (pr : Refines P b)
    (vt : ∀ t, Forest (F t)) (pt : ∀ s, Forest (G s))
    (vp : Cover rows k R F j x) (pp : Tangle.Cover rows k P G l y)
    (cheapV : 200*cost F q (Fintype.card (Fin p → Ω)) ≤ Fintype.card (Fin p → Ω)*M)
    (cheapP : 200*cost G r (Fintype.card (Fin n → Λ)) ≤ Fintype.card (Fin n → Λ)*M) :
    Result n p k M := by
  have big : 30 ≤ 4*M/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have wide : 30 ≤ 4*M/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let X := occurrences (fun i => (rows i).toFinset)
  obtain ⟨f,Z,sub,deg,away,first⟩ := reserve F j x X vc vt big vf cheapV
  have h : (∑ v, (X v).card) = M := by
    unfold X
    rw [sum_occurrences,← total]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (ss i)
  rw [h,← trim_mass rows Z ss sub] at first
  have nd i : (trim rows Z i).Nodup := List.filter_sublist.nodup (ss i)
  have fit i : (trim rows Z i).toFinset.card ≤ r i*(4*M/p) :=
    (List.toFinset_card_of_nodup (nd i)).trans_le (List.filter_sublist.length_le.trans (pf i))
  obtain ⟨g,Y,part,len,miss,second⟩ :=
    reserve G l y (fun i => (trim rows Z i).toFinset) pc pt wide fit cheapP
  simp only [List.toFinset_card_of_nodup (nd _)] at second
  have legalV := legal vp vr away free (copies rows Z c f)
    (fun _ _ _ e => to_source rows Z c f ss e) (fun _ _ e => copy_mem rows Z c f e)
  refine finish rows Z c f Y b g ss hn hp (by omega) (by omega) total vroom proom deg len part
    (by omega) ?_
  refine layer Y g pp pr miss (copies rows Z c f) legalV Sigma.fst
    (fun _ _ _ e => to_source rows Z c f ss e) _ ?_ (fun _ _ m => joint_mem rows Z c f Y b g m)
  intro s a d step
  exact listBefore_of_sublist (paths := fun t : Σₗ i, Fin (r i) => copies rows Z c f t.fst)
    (cut := joint rows Z c f Y b g) (i := s) (copy_simple rows Z c f ss _) (under rows Z c f Y b g s) step

end OnlineReachabilityPreservers.Hinge
