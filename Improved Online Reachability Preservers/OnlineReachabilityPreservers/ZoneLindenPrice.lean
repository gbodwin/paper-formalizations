import OnlineReachabilityPreservers.ZoneLindenWeak

/-! Integer color choices for four different support sizes.
Prices include both clipping and the cost of the peeling tests. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

variable {P x z w a : ℕ}

def Band (a x P : ℕ) : Prop :=
  (a=5 ∧ 3*x ≤ 2*P) ∨ (a=7 ∧ x ≤ P) ∨ (a=9 ∧ 2*x ≤ 3*P) ∨ (a=11 ∧ x ≤ 2*P)

theorem price (pos : 0 < P) (low : P ≤ 3*z) (high : Band a z P)
    (loss : 31*z*w ≤ 2*P^2) : 16*w+5*z < a*P := by
  have sq : 0 < P^2 := by positivity
  have cross := Nat.mul_le_mul_left P low
  apply Nat.lt_of_mul_lt_mul_left (a:=31*z)
  rcases high with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · nlinarith only [loss,sq, show 9*z*z+2*P*P ≤ 9*z*P by zify at *; nlinarith]
  · have b : 3*z*z + P*P ≤ 4*z*P := by
      zify at *; nlinarith
    nlinarith only [loss,sq,cross,b]
  · have b : 8*z*z+3*P*P ≤ 14*z*P := by
      have m : P ≤ 4*z := by omega
      zify at *; nlinarith
    nlinarith only [loss,sq,cross,b]
  · have b : 5*z*z+2*P*P ≤ 11*z*P := by
      have m : P ≤ 5*z := by omega
      zify at *; nlinarith
    nlinarith only [loss,sq,b]

theorem choose (px : 0 < x) (high : Band a x P) :
    ∃ r : ℕ, 0 < r ∧ P ≤ 3*(r*x) ∧ Band a (r*x) P := by
  by_cases big : P ≤ 3*x
  · exact ⟨1,by decide,by simpa,by simpa⟩
  let r := P/(3*x)+1
  have lo := Nat.lt_mul_div_succ P (show 0 < 3*x by omega)
  have hi := Nat.div_mul_le_self P (3*x)
  have low : P ≤ 3*(r*x) := by unfold r; linarith
  have up : 3*(r*x) ≤ 2*P := by unfold r; nlinarith
  refine ⟨r,Nat.succ_pos _,low,?_⟩
  unfold Band at *
  omega

theorem priceSide {I V : Type*} [Fintype I] {X : I → Finset V} {c N m : ℕ}
    (weak : Weak X c m) (pn : 0 < N) (dense : 8*N ≤ M) (pc : 0 < c)
    (pm : 0 < m) (high : Band a (M*c) (N*m)) :
    ∃ r : ℕ, 0 < r ∧ 16*(N*spill X (r*(4*M/N))) + 5*(r*(M*c)) < a*(N*m) := by
  have pM : 0 < M := by omega
  obtain ⟨r,pr,low,up⟩ := choose (Nat.mul_pos pM pc) high
  exact ⟨r,pr,price (Nat.mul_pos pn pm) low up (scaledSpill weak pn dense r)⟩

theorem bands {X Y P Q : ℕ} (pp : 0 < P) (pq : 0 < Q)
    (cx : X ≤ 2*P) (cy : Y ≤ 2*Q) (prod : X*Y ≤ P*Q) :
    ∃ a b : ℕ, a+b ≤ 16 ∧ Band a X P ∧ Band b Y Q := by
  by_cases x : 3*P ≤ 2*X
  · have y : 3*Y ≤ 2*Q := by
      apply Nat.le_of_mul_le_mul_left _ pp
      nlinarith only [Nat.mul_le_mul_right Y x,prod]
    exact ⟨11,5,by decide,Or.inr (Or.inr (Or.inr ⟨rfl,cx⟩)),Or.inl ⟨rfl,y⟩⟩
  by_cases y : 3*Q ≤ 2*Y
  · have z : 3*X ≤ 2*P := by
      apply Nat.le_of_mul_le_mul_left _ pq
      nlinarith only [Nat.mul_le_mul_right X y,prod]
    exact ⟨5,11,by decide,Or.inl ⟨rfl,z⟩,Or.inr (Or.inr (Or.inr ⟨rfl,cy⟩))⟩
  by_cases le : X ≤ P
  · exact ⟨7,9,by decide,Or.inr (Or.inl ⟨rfl,le⟩),Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩))⟩
  have le' : Y ≤ Q := by
    apply Nat.le_of_mul_le_mul_left _ pp
    exact (Nat.mul_le_mul_right Y (le_of_not_ge le)).trans prod
  exact ⟨9,7,by decide,Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩)),Or.inr (Or.inl ⟨rfl,le'⟩)⟩

end OnlineReachabilityPreservers.Linden
