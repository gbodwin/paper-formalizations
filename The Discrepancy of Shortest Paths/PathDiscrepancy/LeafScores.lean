import PathDiscrepancy.Terminals

namespace PathDiscrepancy.Leaves
open Finset Ordered Shortcuts
variable {V R : Type*} [DecidableEq V] [Fintype V]
variable {a : V → V → Prop} {x : V} {p : List V}

def keep (Y : Finset V) := univ.image tip ∪ Y.image core
def port (Y : Finset V) (x : V) : keep Y :=
  ⟨tip x,mem_union_left _ (mem_image_of_mem _ (mem_univ _))⟩

omit [DecidableEq V] [Fintype V] in
theorem single (h : route a x x p) (nd : p.Nodup) : p = [x] := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h.1
  cases t with
  | nil => rfl
  | cons y t =>
    have last := h.2.1
    rw [List.getLast?_cons_cons] at last
    obtain ⟨z,e⟩ := List.getLast?_eq_some_iff.mp last
    exact ((List.nodup_cons.mp nd).1 (by rw [e];simp)).elim

theorem error (Y : Finset V) (x y : V) (ne : x ≠ y) (p : List V)
    (c : V × Bool → Bool) :
    (linearAnswer Y p.toFinset (c ∘ core)).natAbs ≤
      (linearAnswer (keep Y) (tip x :: (p.map core ++ [tip y])).toFinset c).natAbs + 2 := by
  have eq : keep Y ∩ (tip x :: (p.map core ++ [tip y])).toFinset =
      insert (tip x) (insert (tip y) ((Y ∩ p.toFinset).image core)) := by
    ext z
    rcases z with ⟨z,_|_⟩ <;> simp [keep,tip,core]
  have miss (u : V) : tip u ∉ (Y ∩ p.toFinset).image core := by simp [tip,core]
  have diff : tip x ≠ tip y := fun e => ne (congrArg Prod.fst e)
  rw [linearAnswer_eq,linearAnswer_eq,eq,sum_insert (by simp [diff,miss]),
    sum_insert (miss y),sum_image (show Function.Injective (@core V)
      from fun _ _ e => congrArg Prod.fst e).injOn]
  simp only [Function.comp_apply]
  have bound (u : V) : (sign (c (tip u))).natAbs = 1 := by cases c (tip u) <;> rfl
  have hx := bound x
  have hy := bound y
  omega

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {w : V → V → R} {T : V → V → List V}

theorem recover (sys : System a w T) (Y : Finset V) :
    ∃ (b : keep Y → keep Y → Prop) (d : keep Y → keep Y → R)
      (Q : keep Y → keep Y → List (keep Y)), System b d Q ∧ (∀ x, ¬ b x x) ∧
      ∀ c : keep Y → Bool, ∃ z : V → Bool, ∀ x y,
        (linearAnswer Y (T x y).toFinset z).natAbs ≤
          (linearAnswer univ (Q (port Y x) (port Y y)).toFinset c).natAbs + 2 := by
  obtain ⟨u,F,h,paths⟩ := attach sys
  obtain ⟨Q,g,eq⟩ := h.deleted (keep Y)
  refine ⟨_,_,Q,g,?_,?_⟩
  · intro x e
    have nd := (h.shortest x x).2.1.filter (fun v => decide (v ∈ keep Y))
    change (retain (keep Y) (F x x)).Nodup at nd
    rw [e.2.2] at nd
    simp at nd
  intro c
  let b := fun x => if hx : x ∈ keep Y then c ⟨x,hx⟩ else false
  refine ⟨b ∘ core,fun x y => ?_⟩
  by_cases ne : x = y
  · subst y
    rw [single (sys.shortest x x).1 (sys.shortest x x).2.1,linearAnswer_eq]
    by_cases m : x ∈ Y
    · simp [m,sign]; split <;> simp
    simp [m]
  rw [← retained_answer _ _ (eq (port Y x) (port Y y)) c b (fun v => by simp [b,v.property])]
  change _ ≤ (linearAnswer (keep Y) (F (tip x) (tip y)).toFinset b).natAbs + 2
  rw [paths x y ne]
  exact error Y x y ne _ b

end PathDiscrepancy.Leaves
