prelude
import Approx
namespace Sharp
open LocalGraph JointCover TraceBound
variable {n : Nat} {A : Mat n}

def form (A : Mat n) (u v : Vec n) := dot u (mv A v)
theorem formScale (A : Mat n) (x y : Vec n) (a b : Nat) :
    form A (mul a x) (mul b y) = (a : Int)*b*form A x y := by
  unfold form dot mv mul
  rw [← left]
  apply congrZ;intro i _
  simp only [dot,← left]
  apply Eq.trans (b := Z (vs n) fun z => ((a : Int)*x i)*(A i z*((b : Int)*y z)))
  · rw [left]
  · apply congrZ;intro z _;ac_rfl
theorem decompose (A : Mat n) (x y r s : Vec n) :
    form A (plusV x r) (plusV y s) =
    (form A x y + form A x s) + form A r (plusV y s) := by
  have h (u v w : Vec n) : form A (plusV u v) w = form A u w + form A v w := by
    simp only [form,dot,plusV,Int.add_mul,plus]
  rw [h]
  simp only [form,mv,dot,plusV,Int.mul_add,plus]

def Test (A : Mat n) (H : Nat) := ∀ u ∈ net n, ∀ v ∈ net n, sq (form A u v) ≤ H
def Box (A : Mat n) (H : Nat) := ∀ u v, sq (form A u v)*(n*n) ≤ H*(wt u*wt v)

theorem reduce (hn : 0 < n) {H : Nat} (test : Test A H) (big : Box A (2*H)) :
    Box A H := by
  intro x y
  by_cases hx : wt x = 0
  · rw [wt_zero hx]; simp [form,dot,sq,const]
  by_cases hy : wt y = 0
  · rw [wt_zero hy]; simp [form,dot,mv,sq,const]
  obtain ⟨p,u,hu,r,ex,hp,hr,hu'⟩ := approx hn x (by omega)
  obtain ⟨q,v,hv,s,ey,hq,hs,_⟩ := approx hn y (by omega)
  let R := n*n*(n*n)*(H*(wt x*wt y))
  have ht : sq (form A (mul p u) (mul q v))*(n*n) ≤ 16*R := by
    rw [formScale,sq_mul,sq_mul,sq_nat,sq_nat]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hp hq) (test u hu v hv)))
    exact Nat.le_of_eq (by unfold R;rw [show 16=4*4 by decide];ac_rfl)
  have hm : sq (form A (mul p u) s)*(n*n) ≤ (2*65536*4)*R := by
    apply Nat.le_trans (big _ _)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu' hs))
    exact Nat.le_of_eq (by unfold R;ac_rfl)
  have hl : sq (form A r (plusV (mul q v) s))*(n*n) ≤ (2*4*4096)*R := by
    rw [← ey]
    apply Nat.le_trans (big _ _)
    rw [scale_wt]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr))
    exact Nat.le_of_eq (by unfold R;rw [show 4096=64*64 by decide];ac_rfl)
  have aux (a b : Int) : sq (a+b)*(n*n) ≤ 2*(sq a*(n*n)+sq b*(n*n)) := by
    rw [← Nat.add_mul,← Nat.mul_assoc 2];exact Nat.mul_le_mul_right _ (triangle_sq _ _)
  have bound : sq (form A (mul (64*n) x) (mul (64*n) y))*(n*n) ≤ 16777216*R := by
    rw [ex,ey,decompose]
    apply Nat.le_trans (aux _ _)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (aux _ _) hl))
    omega
  rw [formScale,sq_mul,sq_mul,sq_nat] at bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 16777216)
    (Nat.mul_pos (Nat.mul_pos hn hn) (Nat.mul_pos hn hn)))
  apply Nat.le_trans (Nat.le_of_eq (by rw [show 16777216 = 64*64*64*64 by decide];ac_rfl))
    (Nat.le_trans bound (Nat.le_of_eq (by unfold R;ac_rfl)))
theorem uniform (hn : 0 < n) (sym : Symm A) {H : Nat} (hp : 0 < H)
    (test : Test A H) : Box A H := by
  let K := (tr (TraceBound.power A (2*1))).natAbs
  have h (v : Vec n) : wt (mv A v) ≤ K * wt v := by
    rw [← Int.ofNat_le,Int.natCast_mul,cast_wt,cast_wt,
      show (K : Int) = tr (TraceBound.power A (2*1)) from Int.natAbs_of_nonneg (positive sym 1)]
    have hv := frobenius sym 1 v
    rwa [one] at hv
  have ini : Box A (2^(K*(n*n))*H) := by
    intro u v
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (cauchy u (mv A v))
       (Nat.mul_le_mul_left _ (h v))))
    have hh := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=K*(n*n))))
      (Nat.le_mul_of_pos_right _ hp)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ hh)
    exact Nat.le_of_eq (by ac_rfl)
  have down (k) (big : Box A (2^k*H)) : Box A H := by
    induction k with
    | zero => simpa using big
    | succ k ih =>
      apply ih
      apply reduce hn _ (by rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at big;exact big)
      exact fun u hu v hv => Nat.le_trans (test u hu v hv) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  exact down _ ini

theorem operator {H : Nat} (big : Box A H) (u : Vec n) :
    wt (mv A u)*(n*n) ≤ H*wt u := by
  have hh := big (mv A u) u
  rw [form,← cast_wt,sq_nat,Nat.mul_assoc,Nat.mul_left_comm H] at hh
  by_cases he : wt (mv A u) = 0
  · simp [he]
  · exact Nat.le_of_mul_le_mul_left hh (by omega)
end Sharp
