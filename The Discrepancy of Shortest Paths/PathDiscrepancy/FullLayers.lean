import PathDiscrepancy.CutScope

/-! Claim 6.6. Identify the full sequence of layers, with no omissions
or repetitions, from the first lattice column to the last. -/
namespace PathDiscrepancy.Grid
open Finset Ordered Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {E : Finset Edge}
variable {p q r : Site C} {e f : Edge} {B D : Site C → Prop}

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem up_range {X : Type*} (f : X → ℕ) {p : List X} {s : X}
    (start : p.head? = some s) (a : up f p) :
    p.map f = List.range' (f s) p.length := by
  induction p using List.twoStepInduction generalizing s with
  | nil => simp at start
  | singleton x =>
    have eq : x = s := Option.some.inj start
    subst s
    rfl
  | cons_cons x y p _ ih =>
    have eq : x = s := Option.some.inj start
    subst s
    obtain ⟨xy,t⟩ := List.isChain_cons_cons.mp a
    have tail := ih y (s := y) rfl t
    rw [xy] at tail
    exact congrArg (List.cons (f x)) tail

omit [Field R] [IsStrictOrderedRing R] in
theorem full_layers {s t : Site C} {p : List (Site C)} {a : Site C → Site C → Prop}
    (lay : consecutive a level) (h : route a s t p) (u : up level p)
    (span : ∀ x ∈ C, s.1.val ≤ x ∧ x ≤ t.1.val) :
    p.map level = List.range' 0 C.card := by
  have z : level s = 0 := by
    have e : C.filter (fun x => x < s.1.val) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨m,l⟩ := mem_filter.mp hx
      exact l.not_ge (span x m).1
    simp [level,rank,e]
  have last : level t + 1 = C.card := by
    have e : C.filter (fun x => x < t.1.val) = C.erase t.1.val := by
      ext x
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.2.ne,h.1⟩,fun h => ⟨h.2,((span x h.2).2.lt_of_ne h.1)⟩⟩
    rw [level,rank,e,card_erase_add_one t.1.property]
  have hi := (step_count lay h).2.mpr u
  have pos : 0 < p.length := by
    obtain ⟨q,eq⟩ := List.head?_eq_some_iff.mp h.1
    simp [eq]
  unfold steps at hi
  rw [up_range _ h.1 u,z,show p.length = C.card by omega]

theorem walk_last (f : ℕ → ℕ) (i j d : ℕ) {t : Node}
    (h : (gridWalk f i j d).getLast? = some t) : t.1 = i+d := by
  induction d generalizing i j with
  | zero =>
    have z : (i,j) = t := Option.some.inj h
    rw [← z,Nat.add_zero]
  | succ d ih =>
    have e : (gridWalk f (i+1) (j+f i) d).getLast? = some t := by
      rw [gridWalk] at h
      cases eq : gridWalk f (i+1) (j+f i) d with
      | nil => have a := walk_head f (i+1) (j+f i) d; simp [eq] at a
      | cons x xs => simpa [eq] using h
    rw [ih _ _ e]
    omega

end PathDiscrepancy.Grid
