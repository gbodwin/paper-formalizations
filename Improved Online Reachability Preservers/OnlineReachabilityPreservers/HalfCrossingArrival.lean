import OnlineReachabilityPreservers.HalfCrossingQuiet

/-! For a vertex split the only returns to test are from a later
arrival to an earlier one across different copies of a terminal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HalfCrossing
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn
variable {p k : ℕ} {V U : Type} [LinearOrder V] [LinearOrder U]

theorem guarded_steps {rows : Fin p → List U} {G : Fin p → U → Prop}
    {d : ℕ} (v : Fin (d+1) → U) (r : Fin d → Fin p)
    (steps : ∀ i, Before rows (r i) (v i.castSucc) (v i.succ) ∧ G (r i) (v i.succ)) :
    Guarded rows G (v 0) (v (Fin.last d)) (List.ofFn r) := by
  induction d with
  | zero =>
    rw [List.ofFn_zero]
    exact .nil _
  | succ d ih =>
    rw [List.ofFn_succ]
    refine .cons (steps 0) ?_
    exact ih (fun i => v i.succ) (fun i => r i.succ) (fun i => steps i.succ)

/-- The first copy must actually be entered on a later row, and
the last reached on a row earlier than the prospective river. -/
def ArrivalTest (copies : Fin p → List V) (project : V → U) (k : ℕ) : Prop :=
  ∀ {d : ℕ} (v : Fin (d+1) → V) (r : Fin d → Fin p) (i R : Fin p),
    d ≤ k-3 → Function.Injective r → Function.Injective v →
    (∀ j, r j ≠ i ∧ r j ≠ R) → R < i →
    (∀ j, Before copies (r j) (v j.castSucc) (v j.succ)) →
    (∃ a, Before copies i a (v 0)) → (∃ b, Before copies R b (v (Fin.last d))) →
    (∃ j : Fin d, j.val+1 = d ∧ r j < R) →
    project (v 0) ≠ project (v (Fin.last d))

theorem copies_free {copies : Fin p → List V} {rows : Fin p → List U}
    {project : V → U} (free : HalfBridgeFree (Before rows) k)
    (steps : ∀ ⦃i x y⦄, Before copies i x y → Before rows i (project x) (project y))
    (test : ArrivalTest copies project k) : HalfBridgeFree (Before copies) k := by
  intro d small b early
  let t := Fin.last (d+1)
  let G (i : Fin p) (z : U) := z = project (b.vertex t) → i < b.river
  have valid (i : Fin (d+1)) : G (b.arc i) (project (b.vertex i.succ)) := by
    intro same
    by_contra! late
    have before : b.river < b.arc i := lt_of_le_of_ne late (b.river_ne_arc i)
    have pos : 0 < i.val := by
      by_contra! hi
      have eq : i = 0 := Fin.ext (by change i.val = 0; omega)
      have parallel := steps (b.arcStep i)
      rw [same,eq] at parallel
      exact no_parallel_list_steps free (by omega) (b.river_ne_arc 0) (steps b.riverStep) parallel
    have last : i.val < d := by
      by_contra! e
      have id : i = Fin.last d := Fin.ext (by change i.val = d; omega)
      exact late.not_gt (by rw [id]; exact early)
    let l := d-i.val
    let atV (j : Fin (l+1)) : Fin (d+2) := ⟨i.val+1+j.val,by unfold l at j; omega⟩
    let atR (j : Fin l) : Fin (d+1) := ⟨i.val+1+j.val,by unfold l at j; omega⟩
    let v := b.vertex ∘ atV
    let r := b.arc ∘ atR
    have start : v 0 = b.vertex i.succ := rfl
    have finish : v (Fin.last l) = b.vertex t := congrArg b.vertex (Fin.ext
      (show i.val+1+l = d+1 by unfold l; omega))
    have rv : Function.Injective v :=
      b.distinctVertices.comp (fun a c e => Fin.ext (Nat.add_left_cancel
        (show i.val+1+a.val = i.val+1+c.val from congrArg Fin.val e)))
    have rr : Function.Injective r :=
      b.distinctArcs.comp (fun a c e => Fin.ext (Nat.add_left_cancel
        (show i.val+1+a.val = i.val+1+c.val from congrArg Fin.val e)))
    apply test v r (b.arc i) b.river (by unfold l; omega) rr rv _ before
      (fun j => b.arcStep (atR j)) ⟨_,by rw [start]; exact b.arcStep i⟩
      ⟨_,by rw [finish]; exact b.riverStep⟩ _ (by rw [start,finish]; exact same)
    · intro j
      refine ⟨b.distinctArcs.ne ?_,(b.river_ne_arc _).symm⟩
      intro eq
      have : i.val+1+j.val = i.val := congrArg Fin.val eq
      omega
    · let j : Fin l := ⟨l-1,by unfold l; omega⟩
      have eq : atR j = Fin.last d := Fin.ext (show i.val+1+(l-1) = d by unfold l; omega)
      exact ⟨j,show l-1+1 = l by unfold l; omega,by unfold r; rw [Function.comp_apply,eq]; exact early⟩
  have walk := guarded_steps (rows := rows) (G := G) (project ∘ b.vertex) b.arc
    (fun j => ⟨steps (b.arcStep j),valid j⟩)
  have absent : b.river ∉ List.ofFn b.arc := by
    intro hit
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp hit
    exact b.river_ne_arc j eq.symm
  obtain ⟨m,bound,old,river,arrive⟩ := walk.bridge (List.nodup_ofFn.mpr b.distinctArcs)
    absent (steps b.riverStep) (by rw [List.length_ofFn]; omega : (List.ofFn b.arc).length+1 ≤ k)
  exact free bound old (by rw [river]; exact arrive rfl)

end OnlineReachabilityPreservers.HalfCrossing
