import ReachabilityPreservers.Doubling
namespace ReachabilityPreservers.Thin
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G H P : Graph V}
  {w : Level V} {j b k r : ℕ}

def pick (G P A : Graph V) (k : ℕ) :=
  (Search.order V).find? fun p => decide (p ∈ uncovered G P A k)

theorem pick_none {A : Graph V} (h : pick G P A k = none) :
    uncovered G P A k = ∅ := by
  refine eq_empty_of_forall_notMem fun e m => ?_
  have t : e ∈ Search.order V :=
    List.mem_flatMap.mpr ⟨e.1,by simp,List.mem_map.mpr ⟨e.2,by simp,rfl⟩⟩
  exact List.find?_eq_none.mp h _ t (decide_eq_true m)

theorem pick_some {A : Graph V} {p : V × V} (h : pick G P A k = some p) :
    p ∈ uncovered G P A k := of_decide_eq_true (List.find?_some (p := fun q => decide (q ∈ uncovered G P A k)) h)

/-- The left case stops. The right case supplies a set on which to double.
If a sampled graph misses a heavy cut, return G to maintain feasibility. -/
def inspect (G P : Graph V) (k b : ℕ) (w : Level V) (A : Graph V) : Graph V ⊕ Graph V :=
  if Search.test G ∅ P then .inl ∅ else
  match pick G P A k with
  | none => .inl A
  | some p =>
    let C := witness G A p
    if weight w C < 2^b then .inr C else .inl G

theorem inspect_spec (a : State G H b j w) (opt : Preserves G H P)
    {x : Fin ((j+1)*r) → Ticket V} (hx : x ∈ space G w b j r) :
    match inspect G P k b w (draw x) with
    | .inl A => ThinOK G P A k ∧
        (A.card ≤ (b+1)*r*H.card ∨ bad G P w k b x)
    | .inr C => State G H b (j+1) (raiseOn w C) := by
  rw [inspect]
  by_cases t : Search.test G ∅ P = true
  · rw [ite_eq_left t]
    have h := (Search.test_spec _ _ _).mp t
    exact ⟨⟨h.1,fun p hp _ => h.2 p hp⟩,.inl (by simp)⟩
  · rw [ite_eq_right t]
    have pos : 1 ≤ H.card := by
      by_contra! u
      exact t ((Search.test_spec _ _ _).mpr (card_eq_zero.mp (by omega : H.card = 0) ▸ opt))
    cases h : pick G P (draw x) k with
    | none =>
      refine ⟨covered (draw_subset hx) _ (pick_none h),.inl ((draw_card _).trans ?_)⟩
      calc
        _ ≤ (H.card*b+H.card)*r := Nat.mul_le_mul_right _ (Nat.add_le_add a.limit pos)
        _ = _ := by ring
    | some p =>
      simp only
      have m := pick_some h
      by_cases low : weight w (witness G (draw x) p) < 2^b
      · rw [ite_eq_left low]
        exact advance a (filter_subset _ _) low (touches opt m)
      rw [ite_eq_right low]
      exact ⟨⟨by rfl,fun _ _ _ => id⟩,.inr ⟨_,belongs m,le_of_not_gt low,misses _ _ _⟩⟩

def total (b r : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | j, f+1 => ((j+1)*2^b)^((j+1)*r) * total b r (j+1) f

theorem total_pos (b r j f : ℕ) : 0 < total b r j f := by
  induction f generalizing j with
  | zero => exact Nat.one_pos
  | succ f ih =>
    rw [total]
    exact Nat.mul_pos (by positivity) (ih _)

/-- Uniform draws with replacement. Unused rows have their full multiplicity. -/
def law (G P : Graph V) (k b r : ℕ) :
    ℕ → ℕ → Level V → Multiset (Graph V)
  | _, 0, _ => {G}
  | j, f+1, w => (space G w b j r).val.bind fun x =>
      match inspect G P k b w (draw x) with
      | .inl A => Multiset.replicate (total b r (j+1) f) A
      | .inr C => law G P k b r (j+1) f (raiseOn w C)

omit [LinearOrder V] [Fintype V] in
theorem space_card (a : State G H b j w) (r : ℕ) :
    (space G w b j r).card = ((j+1)*2^b)^((j+1)*r) := by
  rw [space,rows_card,pool_card,Nat.add_sub_of_le a.capacity]

theorem cardinal (k r f : ℕ) (opt : Preserves G H P) (a : State G H b j w) :
    (law G P k b r j f w).card = total b r j f := by
  induction f generalizing j w with
  | zero => simp [law,total]
  | succ f ih =>
    rw [law,Multiset.card_bind,← sum_eq_multiset_sum]
    have h : total b r j (f+1) = ∑ _x ∈ space G w b j r, total b r (j+1) f := by
      rw [sum_const,Nat.nsmul_eq_mul,space_card a,total]
    rw [h]
    apply sum_congr rfl
    intro x hx
    have t := inspect_spec (k := k) a opt hx
    simp only [Function.comp_apply]
    split
    · exact Multiset.card_replicate _ _
    next z => rw [z] at t; exact ih t

theorem feasible (k r f : ℕ) (opt : Preserves G H P) (a : State G H b j w) :
    ∀ A ∈ law G P k b r j f w, ThinOK G P A k := by
  induction f generalizing j w with
  | zero =>
    intro A h
    rw [law,Multiset.mem_singleton] at h
    subst A
    exact ⟨by rfl,fun _ _ _ => id⟩
  | succ f ih =>
    intro A h
    rw [law,Multiset.mem_bind] at h
    obtain ⟨x,m,u⟩ := h
    have t := inspect_spec (k := k) a opt (x := x) (mem_val.mp m)
    split at u
    next z =>
      rw [z] at t
      rw [(Multiset.mem_replicate.mp u).2]
      exact t.1
    next z => rw [z] at t; exact ih t A u

end ReachabilityPreservers.Thin
