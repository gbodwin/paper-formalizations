import Shifts
import SourcePaths
namespace BH.Source
open MeasureTheory Finset

variable {m : ℕ}

def row (s : ℕ) (x : Fin m → ℕ) (t : ℕ) :=
  s + ∑ i ∈ univ.filter (fun i : Fin m => i.val < t), x i

def feasible (M C s : ℕ) (x : Fin m → ℕ) :=
  (∀ i, x i ≤ C) ∧ ∀ t ≤ m, 1 ≤ row s x t ∧ row s x t ≤ M

/-- Each path is represented by its unshifted integer row increments. -/
theorem lemma2 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (shift : Fin m → Ω → ℝ) (meas : ∀ i, AEMeasurable (shift i) μ)
    (free : ∀ i, NullSingletonClass (μ.map (shift i))) (D : Finset ℝ)
    (M C : ℕ) (fit : 4*(m+1)*C ≤ M) :
    ∀ᵐ ω ∂μ, ∀ d ∈ D, ∀ s : ℕ, 1 ≤ s → 2*s ≤ M →
    ∃ a : Fin m → ℕ, feasible M C s a ∧
      (∀ i, ∀ b : ℕ, b ≤ C → |(a i:ℝ)+shift i ω-d| ≤ |(b:ℝ)+shift i ω-d|) ∧
      ∀ x : Fin m → ℕ, feasible M C s x → row s x m = row s a m →
        x ≠ a → (∑ i, ((a i:ℝ) + shift i ω)^2) < ∑ i, ((x i:ℝ)+shift i ω)^2 := by
  classical
  let K := (range (C+1)).image (fun z : ℕ => (z:ℝ))
  have mem (b : ℕ) (hb : b ≤ C) : (b:ℝ) ∈ K := mem_image.mpr ⟨b,mem_range.mpr (by omega),rfl⟩
  filter_upwards [unique_displacements μ shift meas free K D ⟨_,mem 0 (by omega)⟩] with ω h
  intro d hd s hs hs'
  obtain ⟨y,hy,uniq⟩ := h d hd
  have sel (i) : ∃ a : ℕ, a ≤ C ∧ (a:ℝ) = y i := by
    obtain ⟨a,ha,h'⟩ := mem_image.mp (hy i).1
    exact ⟨a,Nat.le_of_lt_succ (mem_range.mp ha),h'⟩
  let a := fun i => (sel i).choose
  have le (i) : a i ≤ C := (sel i).choose_spec.1
  have eq (i) : (a i:ℝ) = y i := (sel i).choose_spec.2
  refine ⟨a,⟨le,?_⟩,?_,?_⟩
  · intro t _
    have bound : ∑ i, a i ≤ m*C := by
      apply (sum_le_sum (s:=univ) (fun i _ => le i)).trans
      simp
    have ht := sum_le_sum_of_subset (f:=a) (filter_subset (fun i : Fin m => i.val < t) univ)
    unfold row
    constructor
    · omega
    · linarith
  · intro i b hb
    rw [eq]
    exact (hy i).2 _ (mem b hb)
  intro x hx endpt ne
  simp only [eq]
  apply uniq (fun i => (x i:ℝ)) (fun i => mem _ (hx.1 i))
  · have full : univ.filter (fun i : Fin m => i.val < m) = univ := by
      exact filter_true_of_mem fun i _ => i.isLt
    simp only [row,full,add_right_inj] at endpt
    rw [sum_add_distrib,sum_add_distrib]
    have hya : y = fun i => (a i:ℝ) := funext fun i => (eq i).symm
    rw [hya,← Nat.cast_sum,← Nat.cast_sum,endpt]
  · intro he
    apply ne
    funext i
    exact Nat.cast_injective (R:=ℝ) ((congrFun he i).trans (eq i).symm)

variable {J V : Type}
def common [DecidableEq V] (paths : J → Finset V) (a b : J) := ((paths a) ∩ (paths b)).card

/-- L5 and L12 on the joint overlap event. idx is q times the slope for
L5 and the direction rank for L12. Shared subpaths give the z+1 bound. -/
theorem pair_load [DecidableEq V] (paths : J → Finset V) (idx : J → ℕ)
    (z n q : ℕ) (hz : 0 < z) (u v : V) (I : Finset J)
    (parallel : ∀ a ∈ I, ∀ b ∈ I, idx a = idx b → a ≠ b → Disjoint (paths a) (paths b))
    (coherent : ∀ a ∈ I, ∀ b ∈ I, u ∈ paths a → v ∈ paths a → u ∈ paths b → v ∈ paths b →
      z+1 ≤ common paths a b)
    (overlap : ∀ a ∈ I, ∀ b ∈ I, idx a < idx b →
       common paths a b ≤ 1 ∨
       (common paths a b:ℝ) ≤ 8*q*Real.log n / ((idx b:ℝ) - idx a)) :
    ((I.filter fun j => u ∈ paths j ∧ v ∈ paths j).card:ℝ) ≤ max (16*q*Real.log n / z) 1 := by
  refine incidence _ idx ?_ z n q hz ?_
  · intro a ha b hb h
    obtain ⟨ha',hu,_⟩ := mem_filter.mp ha
    obtain ⟨hb',hu',_⟩ := mem_filter.mp hb
    exact Classical.byContradiction fun hn => disjoint_left.mp (parallel a ha' b hb' h hn) hu hu'
  intro a ha b hb h
  obtain ⟨ha',hu,hv⟩ := mem_filter.mp ha
  obtain ⟨hb',hu',hv'⟩ := mem_filter.mp hb
  have hh := coherent a ha' b hb' hu hv hu' hv'
  rcases overlap a ha' b hb' h with h'|h'
  · omega
  have delta : 0 < (idx b:ℝ)-idx a := sub_pos.mpr (by exact_mod_cast h)
  apply le_trans _ ((le_div_iff₀ delta).mp h')
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show z ≤ common paths a b by omega)) delta.le

end BH.Source
#print axioms BH.Source.lemma2
#print axioms BH.Source.pair_load
