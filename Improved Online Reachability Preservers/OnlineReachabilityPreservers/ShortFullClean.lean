import OnlineReachabilityPreservers.ShortFullCharge

/-! Starting-average cleaning at every full cutoff from seven on for
small path budgets. The reference mass is that of the full input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

open scoped Sigma.Lex

theorem indexed (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (large : 2 ≤ h)
    (room : Room n p h) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  have pn : p ≤ n := (Nat.le_mul_of_pos_left p (by omega : 0 < 200*(h+1))).trans room.1
  have long : p ≤ M := pn.trans dense
  by_cases tall : 8*n ≤ M
  · obtain ⟨H,q,fit,out,nd,ok,inside,len,upper,paid⟩ :=
      width rows ss free large room hp tall (show (∑ i, (rows i).length) = M from rfl)
    let D := 4*M/n
    have pos : 0 < D := Nat.div_pos (by omega) hn
    have rowFit : Fintype.card (Fin q) ≤ p := by simpa using fit
    obtain ⟨A,count,eq⟩ := places out nd H inside hn tall upper
    by_cases enough : A.card ≤ n
    · let copies := splitListVertices out D
      have simple i : (copies i).Nodup := splitListVertices_simple out D i (nd i)
      have legal : localOrderAdmissible false (h+5) copies :=
        ok.split_list_vertices_any (·.fst) (fun {i _ _} => splitListVertices_step (nd i))
      have degree (v : ListVertexBlockIndex out D) :
          (occurrences (fun i => (copies i).toFinset) v).card ≤ D := by
        simpa only [copies,splitListVertices_toFinset] using
          splitVertices_degree (fun i => (out i).toFinset) pos v
      refine regularization_list_frozen_after_kept_vertices copies simple legal hn hp
        dense long (by decide) A enough rowFit
        (fun i => (splitListVertices_length out D i).trans_le (len i)) degree
        ((sum_congr rfl fun i _ => splitListVertices_length out D i).trans_le upper) ?_
      unfold copies D
      erw [eq,Fintype.card_fin]
      norm_num only [Nat.cast_ofNat]
      exact score hn hp tall fit (by simpa using card_le_univ H) count paid
    exact regularization_list_frozen_full_of_width_capped_rows out nd ok hn hp tall long
      (by decide) rowFit len upper (spare tall count paid (lt_of_not_ge enough)) (by norm_num)
  obtain ⟨v,hv,q,hq,out,nd,good,keep,cap,caps⟩ :=
    regularization_list_frozen_low_mass_at_cutoff (h+5) rows ss free.halfFree (by omega)
      hn hp dense long (by change M ≤ _;omega)
  exact ⟨v,hv,q,hq,out,nd,good,by omega,cap,caps⟩

end OnlineReachabilityPreservers.ShortFull
