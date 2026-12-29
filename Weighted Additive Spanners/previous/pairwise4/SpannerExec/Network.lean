import WeightedAdditive.Subset
open Finset
namespace WA.Exec
variable {V α : Type}

/-- Ties go to the first minimizer in list order. -/
def least (f : α → ℚ) : List α → Option α
  | [] => none
  | x::xs =>
    match least f xs with
    | none => some x
    | some y => if f x ≤ f y then some x else some y

theorem least_mem {f : α → ℚ} {xs : List α} {z : α} (e : least f xs = some z) :
    z ∈ xs := by
  induction xs with
  | nil => simp [least] at e
  | cons x xs ih =>
    rw [least] at e
    split at e
    · simp_all
    split at e
    · simp_all
    simp_all

theorem least_le (f : α → ℚ) {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ z, least f xs = some z ∧ f z ≤ f x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [least]
    cases e : least f ys with
    | none =>
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨_,rfl,le_rfl⟩
      obtain ⟨_,he,_⟩ := ih h
      simp [e] at he
    | some z =>
      simp only
      by_cases h : f y ≤ f z
      · rw [ite_eq_left h]
        refine ⟨y,rfl,?_⟩
        rcases List.mem_cons.mp hx with rfl|hx
        · exact le_rfl
        obtain ⟨w,hw,le⟩ := ih hx
        rw [e] at hw
        exact h.trans ((Option.some.inj hw).symm ▸ le)
      rw [ite_eq_right h]
      refine ⟨z,rfl,?_⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · exact le_of_not_ge h
      obtain ⟨w,hw,le⟩ := ih hx
      rw [e] at hw
      exact (Option.some.inj hw).symm ▸ le

structure Network (V : Type) where
  E : Ed V
  w : Sym2 V → ℚ
  pos : ∀ e ∈ E, 0 < w e

namespace Network

def weights (N : Network V) := insert (0:ℚ) (N.E.image N.w)

def peak (N : Network V) := N.weights.max' ⟨0,mem_insert_self ..⟩

theorem peak_le (N : Network V) {a : ℚ} (h : 0 ≤ a) (all : ∀ e ∈ N.E, N.w e ≤ a) :
    N.peak ≤ a := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact h
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact all e he

noncomputable def real (N : Network V) : Graph V where
  E := N.E
  w := fun e => N.w e
  W := N.peak
  nonneg := by exact_mod_cast (le_max' N.weights 0 (mem_insert_self ..))
  pos := fun e he => by exact_mod_cast N.pos e he
  bound := fun e he => by
    exact_mod_cast (le_max' N.weights (N.w e)
      (mem_insert_of_mem (mem_image_of_mem N.w he)))

def checked (E : Ed V) (w : Sym2 V → ℚ) : Option (Network V) :=
  if h : ∀ e ∈ E, 0 < w e then some ⟨E,w,h⟩ else none

theorem checked_iff (E : Ed V) (w : Sym2 V → ℚ) (N : Network V) :
    checked E w = some N ↔ N.E = E ∧ N.w = w := by
  unfold checked
  split
  · cases N
    simp [eq_comm]
  · constructor
    · simp
    rintro ⟨rfl,rfl⟩
    exact False.elim (by apply ‹¬ _›; exact N.pos)

end Network


end WA.Exec
