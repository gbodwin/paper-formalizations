import PolynomialVFT.Prefix
namespace PolynomialVFT
open Finset Relation
namespace Propagation
variable {V : Type} [DecidableEq V]


abbrev Row (V : Type) := Node V → Bool
abbrev Out (V : Type) := Node V → List (Node V)

/-- Amount of adjacency still available to scan in this source row. -/
def potential (U : Finset (Node V)) (adj : Out V) (r : Row V) :=
  ∑ x ∈ U, if r x then 0 else (adj x).length

/-- A worklist iteration costs one pop and one membership probe. On a
discovery charge an additional write and an adjacency read, plus two units
per list element transferred. The counter is a specification of these
operations. The degree need not be computed separately on a machine. -/
def flood (adj : Out V) : ℕ → Row V → List (Node V) → Row V × ℕ
  | 0, r, _ => (r,0)
  | _+1, r, [] => (r,0)
  | m+1, r, x::l =>
    if r x then
      let a := flood adj m r l
      (a.1, a.2 + 2)
    else
      let a := flood adj m (Function.update r x true) (adj x ++ l)
      (a.1, a.2 + 4 + 2*(adj x).length)

theorem drop (U : Finset (Node V)) (adj : Out V) (r : Row V) (x : Node V)
    (hx : x ∈ U) (hr : r x ≠ true) :
    potential U adj (Function.update r x true) + (adj x).length = potential U adj r := by
  unfold potential
  rw [← add_sum_erase _ _ hx,← add_sum_erase U (fun i => if r i then 0 else (adj i).length) hx]
  simp only [Function.update_self,ite_true,zero_add,ite_eq_right hr]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp hi).1]

structure Context (U : Finset (Node V)) (adj : Out V) (P : Node V → Prop) : Prop where
  inside : ∀ x, P x → x ∈ U
  step : ∀ x, P x → ∀ y ∈ adj x, P y

structure Pending (adj : Out V) (P : Node V → Prop) (r : Row V) (l : List (Node V)) : Prop where
  marked : ∀ x, r x = true → P x
  queued : ∀ x ∈ l, P x
  frontier : ∀ x, r x = true → ∀ y ∈ adj x, r y = true ∨ y ∈ l

structure Finish (adj : Out V) (P : Node V → Prop) (r z : Row V) : Prop where
  sound : ∀ x, z x = true → P x
  extendsRow : ∀ x, r x = true → z x = true
  closed : ∀ x, z x = true → ∀ y ∈ adj x, z y = true

variable {U : Finset (Node V)} {adj : Out V} {P : Node V → Prop}
    {r : Row V} {x : Node V} {l : List (Node V)}

omit [DecidableEq V] in
theorem skip (h : Pending adj P r (x::l)) (hx : r x = true) :
    Pending adj P r l := by
  refine ⟨h.marked,fun i hi => h.queued i (.tail x hi),?_⟩
  intro i hi j hj
  rcases h.frontier i hi j hj with hz | hz
  · exact .inl hz
  rcases List.mem_cons.mp hz with rfl | hm
  · exact .inl hx
  · exact .inr hm

theorem discover (c : Context U adj P) (h : Pending adj P r (x::l)) :
    Pending adj P (Function.update r x true) (adj x ++ l) := by
  have hx := h.queued x (by simp)
  constructor
  · intro i hi
    by_cases he : i = x
    · exact he.symm ▸ hx
    rw [Function.update_of_ne he] at hi
    exact h.marked i hi
  · intro i hi
    rcases List.mem_append.mp hi with ha | ha
    · exact c.step x hx i ha
    · exact h.queued i (.tail x ha)
  · intro i hi j hj
    by_cases he : i = x
    · exact .inr (List.mem_append.mpr (.inl (he ▸ hj)))
    rw [Function.update_of_ne he] at hi
    by_cases hjx : j = x
    · simp [hjx]
    rw [Function.update_of_ne hjx]
    rcases h.frontier i hi j hj with ha | ha
    · exact .inl ha
    · exact .inr (List.mem_append.mpr (.inr ((List.mem_cons.mp ha).resolve_left hjx)))

/-- The worklist cannot exhaust its fuel with tasks outstanding. Each new
mark releases the full cost of scanning that vertex's outgoing list. -/
theorem flood_spec (c : Context U adj P) (m : ℕ) (h : Pending adj P r l)
    (hf : l.length + potential U adj r ≤ m) :
    let a := flood adj m r l
    Finish adj P r a.1 ∧
      a.2 + 6*potential U adj a.1 ≤ 4*l.length + 6*potential U adj r := by
  induction m generalizing r l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    refine ⟨⟨h.marked,fun _ hr => hr,fun i hi j hj => ?_⟩,by simp [flood]⟩
    simpa [flood] using h.frontier i hi j hj
  | succ m ih =>
    cases l with
    | nil =>
      refine ⟨⟨h.marked,fun _ hr => hr,fun i hi j hj => ?_⟩,by simp [flood]⟩
      simpa [flood] using h.frontier i hi j hj
    | cons x l =>
      rw [List.length_cons] at hf
      rw [flood,List.length_cons]
      split
      · rename_i hx
        obtain ⟨h1,h2⟩ := ih (skip h hx) (by omega)
        refine ⟨h1,?_⟩
        dsimp only
        omega
      · rename_i hx
        have he := drop U adj r x (c.inside x (h.queued x (by simp))) hx
        obtain ⟨h1,h2⟩ := ih (discover c h) (by rw [List.length_append]; omega)
        rw [List.length_append] at h2
        refine ⟨⟨h1.sound,?_,h1.closed⟩,?_⟩
        · intro i hi
          apply h1.extendsRow
          rw [Function.update_of_ne (show i ≠ x by rintro rfl; contradiction)]
          exact hi
        · dsimp only
          omega
end Propagation
end PolynomialVFT
