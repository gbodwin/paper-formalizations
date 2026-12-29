import Spanning.Sampling
import Spanning.Incidence
import Mathlib.Data.Nat.Log

/-! Realize the sampler mass parameters on the actual graph and bucket. -/
namespace Spanning.Sampling
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

def valence (G : Graph V) (x : V) : ℕ := (G.filter fun e => x = e.1 ∨ x = e.2).card

def vertices (s : State V) (b : ℕ) := univ.filter (s.active b)

def copies (s : State V) (b : ℕ) (e : V × V) : ℕ :=
  (if s.active b e.1 then 1 else 0) + (if s.active b e.2 then 1 else 0)

theorem copies_valid {G : Graph V} {s : State V} {b : ℕ} {e : V × V}
    (he : e ∈ State.pool G s b) : 1 ≤ copies s b e ∧ copies s b e ≤ 2 := by
  have h := (mem_filter.mp he).2
  unfold copies
  split <;> split <;> simp_all

theorem count_ends (s : State V) (b : ℕ) (e : V × V) (ne : e.1 ≠ e.2) :
    (∑ x ∈ vertices s b, if x = e.1 ∨ x = e.2 then 1 else 0 : ℕ) = copies s b e := by
  have split_pair : ∀ x : V, (if x = e.1 ∨ x = e.2 then 1 else 0 : ℕ) =
      (if x = e.1 then 1 else 0) + (if x = e.2 then 1 else 0) := by
    intro x
    by_cases h : x = e.1
    · simp [h,ne]
    · simp [h]
  simp only [split_pair,sum_add_distrib]
  simp [copies,vertices,Finset.sum_ite_eq']

theorem total_eq (G : Graph V) (ne : ∀ e ∈ G, e.1 ≠ e.2) (s : State V) (b : ℕ) :
    total (vertices s b) (valence G) = total (State.pool G s b) (copies s b) := by
  have cv : ∀ x, valence G x = ∑ e ∈ G, if x = e.1 ∨ x = e.2 then 1 else 0 := by
    intro x
    simp [valence]
  unfold total
  simp only [cv]
  rw [sum_comm,State.pool,sum_filter]
  apply sum_congr rfl
  intro e he
  rw [count_ends s b e (ne e he)]
  by_cases h : s.active b e.1 ∨ s.active b e.2
  · simp [h]
  · push Not at h
    simp [copies,h.1,h.2]

def support (A : Finset V) (d : V → ℕ) := A.filter fun x => d x ≠ 0

def groups (A : Finset V) (d : V → ℕ) (i : ℕ) :=
  (support A d).filter fun x => Nat.log 2 (d x) = i

def indices (A : Finset V) (d : V → ℕ) :=
  (support A d).image fun x => Nat.log 2 (d x)

omit [Fintype V] [DecidableEq V] in
theorem weights (A : Finset V) (d : V → ℕ) :
    ∑ i ∈ indices A d, total (groups A d i) d = total A d := by
  unfold indices groups total
  rw [sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx)]
  unfold support
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : d x = 0 <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem band_of_index {A : Finset V} {d : V → ℕ} {i : ℕ} (hi : i ∈ indices A d) :
    Band (groups A d i) d (2^(i+1)) := by
  obtain ⟨x,hx,eq⟩ := mem_image.mp hi
  refine ⟨⟨x,mem_filter.mpr ⟨hx,eq⟩⟩,Nat.two_pow_pos _,?_⟩
  intro y hy
  obtain ⟨a,q⟩ := mem_filter.mp hy
  have nz : d y ≠ 0 := (mem_filter.mp a).2
  rw [← q]
  exact ⟨by rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
            exact Nat.pow_log_le_self _ nz,
    Nat.lt_pow_succ_log_self (by decide) _⟩

theorem corrected (G : Graph V) (ne : ∀ e ∈ G, e.1 ≠ e.2) (s : State V) (b : ℕ)
    (live : (State.pool G s b).Nonempty) :
    let D := total (vertices s b) (valence G)
    let E := State.pool G s b
    let p := ∑ e ∈ E, kept D (copies s b e)
    (1/2 ≤ p ∧ p ≤ 1) ∧ ∀ e ∈ E, kept D (copies s b e) / p = 1/(E.card : ℚ) := by
  rw [total_eq G ne]
  exact edge_sampling live (fun _ h => copies_valid h)

end Spanning.Sampling
