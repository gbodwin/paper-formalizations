import OnlineReachabilityPreservers.QuadraticThreeRows
import OnlineReachabilityPreservers.ExtremalCopyBounds
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.FullThreeLiteralFeasibility

/-! Frozen full-three witnesses in ranges above the quadratic field budgets. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A product bound and lower bounds on both dimensions bound each
dimension individually, by cancellation of the other positive dimension. -/
theorem budget_axis_bounds_of_product {n p N P scale bound : ℕ}
    (Npos : 0 < N) (Ppos : 0 < P) (nFits : N ≤ n) (pFits : P ≤ p)
    (product : scale*(n*p) ≤ bound*(N*P)) :
    scale*n ≤ bound*N ∧ scale*p ≤ bound*P := by
  refine ⟨Nat.le_of_mul_le_mul_right ?_ Ppos, Nat.le_of_mul_le_mul_left ?_ Npos⟩
  · calc
      (scale*n)*P ≤ (scale*n)*p := Nat.mul_le_mul_left _ pFits
      _ = scale*(n*p) := by ring
      _ ≤ bound*(N*P) := product
      _ = (bound*N)*P := by ring
  · calc
      N*(scale*p) ≤ n*(scale*p) := Nat.mul_le_mul_right _ nFits
      _ = scale*(n*p) := by ring
      _ ≤ bound*(N*P) := product
      _ = N*(bound*P) := by ring

/-- The latest-intersection cube bound controls the mass by four times
a seed mass when its loss and the budget product satisfy these inequalities. -/
theorem half_three_mass_le_four_of_scaled_product {n p Q W loss cutoff : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (volume : (8*(n*p))^2 ≤ 121*Q^3) (fit : Q ≤ W+loss)
    (pay : 24*loss+8*(4*n+p) ≤ 6*Q)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*W := by
  let M := ∑ i, (paths i).length
  let S := M-M/4-(4*n+p)
  have cube : S^3 ≤ 6*(n*p)^2 :=
    half_three_latest_intersection_shifted_mass_cube_le hn hp paths simple half three 3
  by_contra! excess
  have floor : 4*(M/4) ≤ M := Nat.mul_div_le _ _
  have gap : 9*Q < 4*S := by dsimp only [S]; omega
  have cap : 8^2*(4*S)^3 ≤ 8^2*(9*Q)^3 := calc
    _ = 4^3*(8^2*S^3) := by ring
    _ ≤ (4^3*6)*(8*(n*p))^2 := by
      convert Nat.mul_le_mul_left (4^3) (Nat.mul_le_mul_left (8^2) cube) using 1
      ring
    _ ≤ (4^3*6)*(121*Q^3) := Nat.mul_le_mul_left _ volume
    _ = (4^3*6*121)*Q^3 := by ring
    _ ≤ (8^2*9^3)*Q^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  exact (not_lt_of_ge cap) (Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ gap (Nat.zero_le _) (by decide : 3 ≠ 0)) (by decide))

private theorem quadratic_budget_product_envelope {n p N P q : ℕ} (large : 16 ≤ q)
    (shape : (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p) (volume : 8*(n*p) ≤ 11*q^9) :
    8*n ≤ 11*N ∧ 8*p ≤ 11*P ∧ 8*(4*n+p) ≤ 47*q^5 := by
  have qPos : 0 < q := by omega
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have exactVolume : N*P = q^9 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits (exactVolume ▸ volume)
  have jump : 4*q^4 ≤ q^5 := calc
    _ ≤ q*q^4 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have charge : 4*(4*N+P) ≤ 17*q^5 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  exact ⟨nCap,pCap,by omega⟩

/-- A product bound above either quadratic field budget suffices for the
four-times mass comparison, allowing different growth in the two budgets. -/
theorem half_three_mass_le_four_in_quadratic_volume_range {n p N P q cutoff : ℕ} (large : 16 ≤ q)
    (shape : (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p) (volume : 8*(n*p) ≤ 11*q^9)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(q^5*(q-1)) := by
  have qPos : 0 < q := by omega
  have hn : 0 < n := (show 0 < N by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le nFits
  have hp : 0 < p := (show 0 < P by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le pFits
  have charge := (quadratic_budget_product_envelope large shape nFits pFits volume).2.2
  have balance : q^5*(q-1)+q^5 = q^6 := calc
    _ = q^5*((q-1)+1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]; ring
  have square : (8*(n*p))^2 ≤ 121*(q^6)^3 := calc
    _ ≤ (11*q^9)^2 := Nat.pow_le_pow_left volume 2
    _ = _ := by ring
  have scale : 71*q^5 ≤ 6*q^6 := calc
    _ ≤ (6*q)*q^5 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  exact half_three_mass_le_four_of_scaled_product hn hp square balance.ge (by omega) paths simple half three

/-- In a box of multiplicative width nine eighths above either quadratic
budget, half-three mass is at most four times the one-layer-short witness. -/
theorem half_three_mass_le_four_near_quadratic_budgets {n p N P q cutoff : ℕ} (large : 16 ≤ q)
    (shape : (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nBounds : N ≤ n ∧ 8*n ≤ 9*N) (pBounds : P ≤ p ∧ 8*p ≤ 9*P)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(q^5*(q-1)) := by
  have volume : N*P = q^9 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 8*(n*p) ≤ 11*q^9 := by
    have scale : 8*(8*(n*p)) ≤ 8*(11*q^9) := calc
      _ = (8*n)*(8*p) := by ring
      _ ≤ (9*N)*(9*P) := Nat.mul_le_mul nBounds.2 pBounds.2
      _ = 81*q^9 := by rw [← volume]; ring
      _ ≤ _ := by omega
    omega
  exact half_three_mass_le_four_in_quadratic_volume_range large shape nBounds.1 pBounds.1
    product paths simple half three

/-- The latest-intersection count can use any division parameter. The
two scaled inequalities record the cube bound and the mass charge. -/
theorem half_three_mass_le_four_of_latest_hit_budget
    {n p Q W loss cutoff divisor threshold numerator denominator : ℕ}
    (hn : 0 < n) (hp : 0 < p) (divisorLarge : 2 ≤ divisor) (denPositive : 0 < denominator)
    (volume : (denominator*(n*p))^2 ≤ numerator^2*Q^3)
    (cubeScale : 6*divisor^3*numerator^2 ≤ denominator^2*threshold^3)
    (fit : Q ≤ W+loss)
    (pay : 4*(divisor-1)*loss+divisor*(divisor*n+p)+threshold*Q ≤ 4*(divisor-1)*Q)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*W := by
  let M := ∑ i, (paths i).length
  let C := divisor*n+p
  let S := M-M/divisor-C
  have dPositive : 0 < divisor := by omega
  have dPredPositive : 0 < divisor-1 := by omega
  have next : divisor-1+1 = divisor := Nat.sub_add_cancel (by omega)
  have cube : S^3 ≤ 6*(n*p)^2 := by
    have bound := half_three_latest_intersection_shifted_mass_cube_le hn hp paths simple half three (divisor-1)
    rw [next] at bound
    exact bound
  by_contra! excess
  change 4*W < M at excess
  have massScale : 4*(divisor-1)*W < (divisor-1)*M := by
    simpa only [Nat.mul_assoc, Nat.mul_comm 4 (divisor-1)] using
      Nat.mul_lt_mul_of_pos_left excess dPredPositive
  have balance : (divisor-1)*M+M = divisor*M := calc
    _ = (divisor-1+1)*M := by ring
    _ = _ := by rw [next]
  have ledger : (divisor-1)*M ≤ divisor*S+divisor*C := by
    have massLe : M ≤ S+C+M/divisor := by dsimp only [S]; omega
    have scaled := Nat.mul_le_mul_left divisor massLe
    rw [Nat.mul_add, Nat.mul_add, ← balance] at scaled
    have floor : divisor*(M/divisor) ≤ M := Nat.mul_div_le _ _
    omega
  have fitScaled : 4*(divisor-1)*Q ≤ 4*(divisor-1)*W+4*(divisor-1)*loss := by
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left (4*(divisor-1)) fit
  have gap : threshold*Q < divisor*S := by change _ + divisor*C + _ ≤ _ at pay; omega
  have cap : denominator^2*(divisor*S)^3 ≤ denominator^2*(threshold*Q)^3 := calc
    _ = divisor^3*(denominator^2*S^3) := by ring
    _ ≤ divisor^3*(denominator^2*(6*(n*p)^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cube)
    _ = (6*divisor^3)*(denominator*(n*p))^2 := by ring
    _ ≤ (6*divisor^3)*(numerator^2*Q^3) := Nat.mul_le_mul_left _ volume
    _ = (6*divisor^3*numerator^2)*Q^3 := by ring
    _ ≤ (denominator^2*threshold^3)*Q^3 := Nat.mul_le_mul_right _ cubeScale
    _ = _ := by ring
  have strict : denominator^2*(threshold*Q)^3 < denominator^2*(divisor*S)^3 :=
    Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ gap (Nat.zero_le _) (by decide : 3 ≠ 0))
      (by positivity)
  exact (not_lt_of_ge cap) strict

/-- With a larger input scale, the latest-intersection cube estimate
supports a budget product twice as large. -/
theorem half_three_mass_le_four_of_product_factor_two {n p Q W loss cutoff : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (volume : (n*p)^2 ≤ 4*Q^3) (fit : Q ≤ W+loss)
    (pay : 7*loss+2*(8*n+p) ≤ Q)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*W := by
  let M := ∑ i, (paths i).length
  let S := M-M/8-(8*n+p)
  have cube : S^3 ≤ 6*(n*p)^2 :=
    half_three_latest_intersection_shifted_mass_cube_le hn hp paths simple half three 7
  by_contra! excess
  have floor : 8*(M/8) ≤ M := Nat.mul_div_le _ _
  have gap : 6*Q < 2*S := by dsimp only [S]; omega
  have cap : (2*S)^3 ≤ (6*Q)^3 := calc
    _ = 8*S^3 := by ring
    _ ≤ 8*(6*(n*p)^2) := Nat.mul_le_mul_left _ cube
    _ = 48*(n*p)^2 := by ring
    _ ≤ 48*(4*Q^3) := Nat.mul_le_mul_left _ volume
    _ = 192*Q^3 := by ring
    _ ≤ 216*Q^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  exact (not_lt_of_ge cap) (pow_lt_pow_left₀ gap (Nat.zero_le _) (by decide : 3 ≠ 0))

/-- At larger quadratic field orders, the volume comparison admits a
factor two over the field budget product. -/
theorem half_three_mass_le_four_in_quadratic_double_volume_range {n p N P q cutoff : ℕ} (large : 43 ≤ q)
    (shape : (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p) (volume : n*p ≤ 2*q^9)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(q^5*(q-1)) := by
  have qPos : 0 < q := by omega
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^9 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 1*(n*p) ≤ 2*(N*P) := by simpa [baseVolume] using volume
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits product
  simp only [Nat.one_mul] at nCap pCap
  have qOrder : q^4 ≤ q^5 := Nat.pow_le_pow_right qPos (by decide)
  have dims : N ≤ q^5 ∧ P ≤ q^5 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨qOrder,le_rfl⟩
    · exact ⟨le_rfl,qOrder⟩
  have nFull := nCap.trans (Nat.mul_le_mul_left 2 dims.1)
  have pFull := pCap.trans (Nat.mul_le_mul_left 2 dims.2)
  have square : (n*p)^2 ≤ 4*(q^6)^3 := by
    calc
      _ ≤ (2*q^9)^2 := Nat.pow_le_pow_left volume 2
      _ = _ := by ring
  have balanced : q^5*(q-1)+q^5 = q^6 := by
    calc
      _ = q^5*((q-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]; ring
  have charge : 43*q^5 ≤ q^6 := by
    calc
      _ ≤ q*q^5 := Nat.mul_le_mul_right _ large
      _ = _ := by ring
  exact half_three_mass_le_four_of_product_factor_two (Npos.trans_le nFits) (Ppos.trans_le pFits)
    square balanced.ge (by omega) paths simple half three

/-- At the stated field order, this mass comparison allows three times the field budget product. -/
theorem half_three_mass_le_four_in_quadratic_triple_volume_range {n p N P q cutoff : ℕ} (large : 1066 ≤ q)
    (shape : (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p) (volume : n*p ≤ 3*q^9)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(q^5*(q-1)) := by
  have qPos : 0 < q := by omega
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^9 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 1*(n*p) ≤ 3*(N*P) := by simpa [baseVolume] using volume
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits product
  simp only [Nat.one_mul] at nCap pCap
  have qOrder : q^4 ≤ q^5 := Nat.pow_le_pow_right qPos (by decide)
  have dims : N ≤ q^5 ∧ P ≤ q^5 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨qOrder,le_rfl⟩
    · exact ⟨le_rfl,qOrder⟩
  have nFull := nCap.trans (Nat.mul_le_mul_left 3 dims.1)
  have pFull := pCap.trans (Nat.mul_le_mul_left 3 dims.2)
  have square : (1*(n*p))^2 ≤ 3^2*(q^6)^3 := by
    calc
      _ ≤ (3*q^9)^2 := Nat.pow_le_pow_left (by simpa using volume) 2
      _ = _ := by ring
  have balanced : q^5*(q-1)+q^5 = q^6 := by
    calc
      _ = q^5*((q-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]; ring
  have charge : 5326*q^5 ≤ 5*q^6 := by
    calc
      _ ≤ (5*q)*q^5 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact half_three_mass_le_four_of_latest_hit_budget (divisor := 41) (threshold := 155)
    (Npos.trans_le nFits) (Ppos.trans_le pFits) (by decide) (by decide)
    square (by decide) balanced.ge (by omega) paths simple half three

private theorem quadraticForwardReserve {q n p : ℕ} (large : 16 ≤ q) (vertexFit : q^4 ≤ n)
    (rowFit : q^5 ≤ p) (rowCap : p ≤ 3*q^5) :
    p-q^5 ≤ ((n-(q-1)*q^3)/2)*((n-(q-1)*q^3)-(n-(q-1)*q^3)/2) := by
  let r := n-(q-1)*q^3
  let extra := p-q^5
  have mask : (q-1)*q^3+q^3 = q^4 := calc
    _ = ((q-1)+1)*q^3 := by ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]; ring
  have room : q^3 ≤ r := by dsimp only [r]; omega
  have scale : 8*q^2 ≤ q^3 := calc
    _ ≤ q*q^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have count : extra ≤ 2*q^5 := by dsimp only [extra]; omega
  have product : 2*q^5 ≤ (r/2)*(r-r/2) := calc
    _ = (2*q^2)*q^3 := by ring
    _ ≤ (2*q^2)*(2*(r-r/2)) := Nat.mul_le_mul_left _ (by omega)
    _ = (4*q^2)*(r-r/2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact count.trans product

private theorem quadraticForwardExact {q n p : ℕ} (large : 16 ≤ q) (vertexFit : q^4 ≤ n)
    (rowFit : q^5 ≤ p) (rowCap : p ≤ 3*q^5)
    (rows : Fin (q^5) → List (Fin ((q-1)*q^3))) (injective : Function.Injective rows)
    (well : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : BridgeFree (Before rows) 3) :
    ∃ candidate : Fin p → List (Fin n), Function.Injective candidate ∧
      (∀ i, candidate i ≠ [] ∧ (candidate i).Nodup) ∧ BridgeFree (Before candidate) 3 ∧
      (∑ i, (rows i).length) ≤ ∑ i, (candidate i).length := by
  let available := n-(q-1)*q^3
  let extra := p-q^5
  have enough : extra ≤ available+2*((available/2)*(available-available/2)) := by
    have cap := quadraticForwardReserve large vertexFit rowFit rowCap
    change extra ≤ (available/2)*(available-available/2) at cap
    omega
  have vertexSum : (q-1)*q^3+available = n := Nat.add_sub_of_le
    ((Nat.mul_le_mul_right (q^3) (Nat.sub_le q 1)).trans (by convert vertexFit using 1; ring))
  have pathSum : q^5+extra = p := Nat.add_sub_of_le rowFit
  obtain ⟨padding,padDistinct,padRows,padFree⟩ := literal_full_three_feasible_iff.mpr enough
  obtain ⟨joined,joinedDistinct,joinedRows,joinedFree,joinedMass⟩ :=
    exists_literal_full_disjoint_union rows padding injective padDistinct well padRows free padFree
  let Output (v r : ℕ) : Prop := ∃ candidate : Fin r → List (Fin v), Function.Injective candidate ∧
    (∀ i, candidate i ≠ [] ∧ (candidate i).Nodup) ∧ BridgeFree (Before candidate) 3 ∧
    (∑ i, (rows i).length) ≤ ∑ i, (candidate i).length
  have combined : Output ((q-1)*q^3+available) (q^5+extra) :=
    ⟨joined,joinedDistinct,joinedRows,joinedFree,by rw [joinedMass]; omega⟩
  rwa [vertexSum,pathSum] at combined

/-- The product range around either quadratic field budget preserves all starting-average caps. -/
private theorem quadratic_frozen_full_three_of_axis_bounds (F : Type*)
    [Field F] [Fintype F] (large : 16 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (nCap : n ≤ 3*N) (pCap : p ≤ 3*P)
    (upperMass : ∀ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) →
      HalfBridgeFree (Before paths) 3 →
      (∑ i, (paths i).length) ≤ 4*((Fintype.card F)^5*(Fintype.card F-1))) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (Fintype.card F)^5*(Fintype.card F-1) ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  change (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4) at shape
  have qLarge : 16 ≤ q := large
  let m := q-1
  let W := q^5*m
  have qPos : 0 < q := Fintype.card_pos
  have two : 2 ≤ m := by dsimp only [m]; omega
  have fits : m ≤ q := Nat.sub_le _ _
  have hp : 0 < p := (show 0 < P by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le pFits
  have hn : 0 < n := (show 0 < N by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le nFits
  obtain ⟨v,r,len,deg,sized⟩ : ∃ v r len deg,
      (N = q^4 ∧ P = q^5 ∧ v = m*q^3 ∧ r = q^5 ∧ len = m ∧ deg = q^2) ∨
      (N = q^5 ∧ P = q^4 ∧ v = q^5 ∧ r = m*q^3 ∧ len = q^2 ∧ deg = m) := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,_,_,Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨_,_,_,_,Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have mCube : m*q^3 ≤ q^4 := calc
    _ ≤ q*q^3 := Nat.mul_le_mul_right _ fits
    _ = _ := by ring
  have dims : v ≤ N ∧ r ≤ P := by
    rcases sized with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨mCube,le_rfl⟩
    · exact ⟨le_rfl,mCube⟩
  have partBalance : v*deg = W ∧ r*len = W := by
    rcases sized with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      constructor <;> dsimp only [W] <;> ring
  have Wcap : W ≤ q^6 := calc
    _ ≤ q^5*q := Nat.mul_le_mul_left _ fits
    _ = _ := by ring
  have measure : N*deg ≤ q^6 ∧ P*len ≤ q^6 := by
    rcases sized with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨le_of_eq (by ring),Wcap⟩
    · exact ⟨Wcap,le_of_eq (by ring)⟩
  have lLarge : 2 ≤ len := by
    rcases sized with ⟨_,_,_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩
    · exact two
    · nlinarith
  have layerShape : (v = m*q^3 ∧ r = q^5 ∧ len = m ∧ deg = q^2) ∨
      (v = q^5 ∧ r = m*q^3 ∧ len = q^2 ∧ deg = m) :=
    sized.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  obtain ⟨rows,injective,lengths,free,mass,degree,_⟩ := quadratic_full_three_rows_on_layers F two fits layerShape
  have long (i) : 2 ≤ (rows i).length := (lengths i).2.symm ▸ lLarge
  have present (i) : rows i ≠ [] ∧ (rows i).Nodup :=
    ⟨List.length_pos_iff.mp (lt_of_lt_of_le (by decide) (long i)),(lengths i).1⟩
  obtain ⟨candidate,candidateDistinct,candidateRows,candidateFree,candidateMass⟩ :
      ∃ candidate : Fin p → List (Fin n), Function.Injective candidate ∧
        (∀ i, candidate i ≠ [] ∧ (candidate i).Nodup) ∧ BridgeFree (Before candidate) 3 ∧
        (∑ i, (rows i).length) ≤ ∑ i, (candidate i).length := by
    rcases sized with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact quadraticForwardExact large nFits pFits pCap rows injective present free
    · have pLe : p ≤ n := by
        have scale : 3*q^4 ≤ q^5 := calc
          _ ≤ q*q^4 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
        omega
      simpa only [one_mul] using exists_literal_full_disjoint_copies_with_singletons (t := 1)
        rows (fun i => (lengths i).1) long (by decide) free
        (by simpa only [one_mul] using nFits)
        (by simpa only [one_mul] using dims.2.trans pFits)
        (by simpa only [one_mul] using (Nat.sub_le p (m*q^3)).trans pLe)
  obtain ⟨paths,distinct,valid,half,maximal,_,_⟩ := localOrderDistinctExtremal_isDense (k := 3) true hp
    ⟨candidate,candidateDistinct,candidateRows,candidateFree.halfFree⟩
  let M := ∑ i, (paths i).length
  have exactMass : (∑ i, (rows i).length) = W := mass.trans partBalance.2
  have witnessLe : (∑ i, (rows i).length) ≤ M := candidateMass.trans
    (maximal candidate candidateDistinct candidateRows candidateFree.halfFree)
  have lower : W ≤ M := exactMass.symm.trans_le witnessLe
  have upper : M ≤ 4*W := upperMass paths (fun i => (valid i).2) half
  have fraction : 3*q^6 ≤ 4*W := calc
    _ = q^5*(3*q) := by ring
    _ ≤ q^5*(4*m) := Nat.mul_le_mul_left _ (by dsimp only [m]; omega)
    _ = _ := by dsimp only [W]; ring
  have capsAt {B b w C : ℕ} (bPos : 0 < b) (fit : B ≤ b) (near : b ≤ 3*C)
      (exactVolume : B*w = W) (scale : C*w ≤ q^6) :
      (M:ℝ)/(4*(b:ℝ)) ≤ w ∧ (w:ℝ) ≤ 4*(M:ℝ)/b := by
    have low : W ≤ b*w := exactVolume.symm.trans_le (Nat.mul_le_mul_right _ fit)
    have high : b*w ≤ 3*q^6 := calc
      _ ≤ (3*C)*w := Nat.mul_le_mul_right _ near
      _ = 3*(C*w) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ scale
    have enough : b*w ≤ 4*M := by omega
    have pos : (0:ℝ) < b := Nat.cast_pos.mpr bPos
    have lowerR : (M:ℝ) ≤ 4*((b:ℝ)*w) := by exact_mod_cast upper.trans (Nat.mul_le_mul_left 4 low)
    have upperR : (b:ℝ)*w ≤ 4*(M:ℝ) := by exact_mod_cast enough
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,(le_div_iff₀ pos).mpr ?_⟩
    · convert lowerR using 1
      ring
    · simpa only [mul_comm (w:ℝ)] using upperR
  have caps : frozenListCaps n p M rows := by
    simp only [frozenListCaps,degree,fun i => (lengths i).2]
    exact ⟨fun _ => capsAt hn (dims.1.trans nFits) nCap partBalance.1 measure.1,
      fun _ => capsAt hp (dims.2.trans pFits) pCap partBalance.2 measure.2⟩
  exact ⟨paths,distinct,valid,half,maximal,v,dims.1.trans nFits,r,dims.2.trans pFits,
    rows,injective,present,free,exactMass,witnessLe,by rw [exactMass]; exact upper,caps⟩

theorem localOrderDistinctExtremal_frozen_full_three_in_quadratic_volume_range (F : Type*)
    [Field F] [Fintype F] (large : 16 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (product : 8*(n*p) ≤ 11*(Fintype.card F)^9) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (Fintype.card F)^5*(Fintype.card F-1) ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  have ⟨nCap,pCap,_⟩ := quadratic_budget_product_envelope large shape nFits pFits product
  exact quadratic_frozen_full_three_of_axis_bounds F large shape nFits pFits (by omega) (by omega)
    (fun paths valid half => half_three_mass_le_four_in_quadratic_volume_range large shape nFits pFits
      product paths valid half le_rfl)

/-- If the quadratic field order is at least 43, either field
budget can grow up to a total factor two in the product. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_quadratic_double_volume_range (F : Type*)
    [Field F] [Fintype F] (large : 43 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (product : n*p ≤ 2*(Fintype.card F)^9) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (Fintype.card F)^5*(Fintype.card F-1) ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  have qPos : 0 < q := Fintype.card_pos
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^9 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have retained : 1*(n*p) ≤ 2*(N*P) := by simpa [baseVolume] using product
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits retained
  simp only [Nat.one_mul] at nCap pCap
  exact quadratic_frozen_full_three_of_axis_bounds F (by omega) shape nFits pFits (by omega) (by omega)
    (fun paths valid half => half_three_mass_le_four_in_quadratic_double_volume_range large
      shape nFits pFits product paths valid half le_rfl)

/-- The starting-average caps hold up to three times the field budget product at the stated field order. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_quadratic_triple_volume_range (F : Type*)
    [Field F] [Fintype F] (large : 1066 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (product : n*p ≤ 3*(Fintype.card F)^9) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (Fintype.card F)^5*(Fintype.card F-1) ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  have qPos : 0 < q := Fintype.card_pos
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^9 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have retained : 1*(n*p) ≤ 3*(N*P) := by simpa [baseVolume] using product
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits retained
  simp only [Nat.one_mul] at nCap pCap
  exact quadratic_frozen_full_three_of_axis_bounds F (by omega) shape nFits pFits nCap pCap
    (fun paths valid half => half_three_mass_le_four_in_quadratic_triple_volume_range large
      shape nFits pFits product paths valid half le_rfl)

/-- At either quadratic budget and all larger counts up to nine eighths
of both coordinates, the literal half-three maximum is achieved. An
output using one fewer layer fits both budgets, meets the four original
average caps, and retains a quarter of the maximum. -/
theorem localOrderDistinctExtremal_frozen_full_three_near_quadratic_budgets (F : Type*)
    [Field F] [Fintype F] (large : 16 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^4 ∧ P = q^5) ∨ (N = q^5 ∧ P = q^4))
    (nBounds : N ≤ n ∧ 8*n ≤ 9*N) (pBounds : P ≤ p ∧ 8*p ≤ 9*P) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (Fintype.card F)^5*(Fintype.card F-1) ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  have volume : N*P = q^9 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 8*(n*p) ≤ 11*q^9 := by
    have scale : 8*(8*(n*p)) ≤ 8*(11*q^9) := calc
      _ = (8*n)*(8*p) := by ring
      _ ≤ (9*N)*(9*P) := Nat.mul_le_mul nBounds.2 pBounds.2
      _ = 81*q^9 := by rw [← volume]; ring
      _ ≤ _ := by omega
    omega
  exact localOrderDistinctExtremal_frozen_full_three_in_quadratic_volume_range F
    large shape nBounds.1 pBounds.1 product

end OnlineReachabilityPreservers
