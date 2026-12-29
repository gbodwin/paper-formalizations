import Spanning.Axis

namespace Spanning.Multi
open Finset Color
variable {n b : ℕ} {G : Graph (Vertex n)}

def minDegree (G : Graph (Vertex n)) (hn : 2 ≤ n) :=
  (univ.image (deg G)).min' ⟨_,mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,rfl⟩⟩

theorem min_lower (G : Graph (Vertex n)) (hn : 2 ≤ n) (v : Vertex n) :
    minDegree G hn ≤ deg G v :=
  min'_le _ _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)

def delta (G : Graph (Vertex n)) (hn : 2 ≤ n) (b : ℕ) := max b (minDegree G hn)

theorem cutoff_threshold (G : Graph (Vertex n)) (hn : 2 ≤ n) (b : ℕ) :
    Threshold G b (delta G hn b) := by
  refine ⟨le_max_left ..,?_⟩
  rcases le_total (minDegree G hn) b with le|le
  · exact Or.inl (max_eq_left le).symm
  · exact Or.inr fun v => (max_eq_right le).le.trans (min_lower G hn v)

theorem cutoff_iff (G : Graph (Vertex n)) (hn : 2 ≤ n) (b : ℕ) (e : Vertex n × Vertex n) :
    min (deg G e.1) (deg G e.2) < delta G hn b ↔ min (deg G e.1) (deg G e.2) < b := by
  have a := min_lower G hn e.1
  have c := min_lower G hn e.2
  unfold delta
  omega

def degreePower : Mode → ℕ
| .three => 2
| .five => 3

theorem exists_root (m : Mode) (n : ℕ) : ∃ k : ℕ, n ≤ k^degreePower m := by
  refine ⟨n,?_⟩
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have a : 1 ≤ degreePower m := by cases m <;> decide
    simpa using Nat.pow_le_pow_right (by omega : 0 < n+1) a

def base (m : Mode) (n : ℕ) :=
  Nat.find (exists_root m n)

theorem base_spec (m : Mode) (hn : 2 ≤ n) :
    0 < base m n ∧ (base m n-1)^degreePower m < n ∧ n ≤ (base m n)^degreePower m := by
  have p : n ≤ (base m n)^degreePower m := Nat.find_spec (exists_root m n)
  have a : 0 < base m n := by
    by_contra no
    have eq : base m n = 0 := by omega
    rw [eq] at p
    cases m <;> simp [degreePower] at p <;> omega
  exact ⟨a,lt_of_not_ge (Nat.find_min (exists_root m n) (Nat.sub_lt a (by decide))),p⟩

theorem cutoff_exact (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) :
    Cutoff G m (delta G hn (base m n)) := by
  rcases (cutoff_threshold G hn (base m n)).2 with eq|all
  · right
    rw [← eq]
    have p := (base_spec m hn).2.1.le
    cases m <;> exact p
  · exact Or.inl all

end Spanning.Multi
