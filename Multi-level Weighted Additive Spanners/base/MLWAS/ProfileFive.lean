import MLWAS.RealRates
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {T : ℕ → Finset V} {R f : ℕ → Edges V} {L : ℕ}

theorem expensive {A : ℝ} (pos : 0 ≤ A)
    (cond : ∀ i < L, (count G T i:ℝ)*Real.sqrt (T 0).card ≤ A*Fintype.card V ∨
      (count G T i:ℝ)*(T 0).card ≤ (A*(R i).card)^2) :
    total G T L R * Real.sqrt (T 0).card ≤ A*Fintype.card V*cost L R := by
  unfold total cost
  rw [sum_mul,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  unfold price; dsimp only
  rcases cond i (mem_range.mp hi) with u|u
  · apply le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (Real.sqrt_nonneg _))
    convert mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) (R i).card) using 1; ring
  · have s : Real.sqrt (count G T i)*Real.sqrt (T 0).card ≤ A*(R i).card := by
      rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
      exact ⟨by positivity,u⟩
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
    convert mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) using 1 <;> ring

theorem few_levels (h : 0 < L) (a : (T 0).card ≤ count G T 0) :
    Dense G T L (Real.sqrt L) := by
  have s : ((T 0).card:ℝ) ≤ incidence G T L := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr a).trans
    exact single_le_sum (f := fun i => (count G T i:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr h)
  have v : tailMass G T L ≤ ∑ i ∈ range L, Real.sqrt (count G T i) := by
    apply sum_le_sum
    intro i _
    unfold massAt
    split
    · positivity
    exact le_rfl
  have cs := sum_mul_sq_le_sq_mul_sq (range L) (fun _ => (1:ℝ))
    (fun i => Real.sqrt (count G T i))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Real.sq_sqrt
    (Nat.cast_nonneg _)] at cs
  have l : (∑ i ∈ range L, Real.sqrt (count G T i)) ≤ Real.sqrt L * Real.sqrt (incidence G T L) := by
    rw [← Real.sqrt_mul (by positivity)]
    have p : 0 ≤ incidence G T L := (Nat.cast_nonneg _).trans s
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact cs
  apply (mul_le_mul_of_nonneg_right (v.trans l) (Real.sqrt_nonneg _)).trans
  have p : 0 ≤ incidence G T L := (Nat.cast_nonneg _).trans s
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt s)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt p)

theorem five (G : Graph V) (nested : Antitone T) (L : ℕ) :
    ∃ f, traces G T L f ∧ Feasible (network G T nested) L (output G T L f) ∧
      ∀ R, Feasible (network G T nested) L R →
        (cost L (output G T L f):ℝ) ≤ 4*logCost G*total G T L R ∧
        ∀ A : ℝ, 0 ≤ A →
          (Dense G T L A →
            (cost L (output G T L f):ℝ)*Real.sqrt (T 0).card ≤
              4*logCost G*(1+2*A)*Fintype.card V*cost L R) ∧
          ((∀ i < L, (count G T i:ℝ)*Real.sqrt (T 0).card ≤ A*Fintype.card V ∨
            (count G T i:ℝ)*(T 0).card ≤ (A*(R i).card)^2) →
            (cost L (output G T L f):ℝ)*Real.sqrt (T 0).card ≤
              4*logCost G*A*Fintype.card V*cost L R) := by
  obtain ⟨f,h,_⟩ := Cube.five G nested L
  obtain ⟨ok,u⟩ := profile nested (f:=f) (G:=G) (L:=L) h
  refine ⟨_,h,ok,fun R o => ⟨u _ o,?_⟩⟩
  intro A pos
  have m := mul_le_mul_of_nonneg_right (u R o) (Real.sqrt_nonneg (T 0).card)
  rw [mul_assoc (4*(logCost G:ℝ))] at m
  constructor
  · intro good
    exact m.trans ((mul_le_mul_of_nonneg_left (total_rate nested o pos good)
      (by positivity : (0:ℝ) ≤ 4*logCost G)).trans_eq (by ring))
  · intro good
    exact m.trans ((mul_le_mul_of_nonneg_left (expensive pos good)
      (by positivity : (0:ℝ) ≤ 4*logCost G)).trans_eq (by ring))

end
end MLWAS.Continuous.Pack

