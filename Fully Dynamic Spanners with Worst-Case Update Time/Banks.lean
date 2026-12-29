import BanksScale
namespace DynamicSpanners.Regroup.Link.Cycle
open Plan
variable {n : ℕ}

theorem calibration {p M : ℕ} (n2 : 2 ≤ n) (r : trials p n ≤ n) (m : M ≤ n^6) :
    clock (4*n^2) < 2^depth n ∧ 2*(2*n^p) ≤ 2^trials p n ∧
    2*(2*n^p)*(trials p n*(10*M^2)) ≤ 2^drawsAt p n := by
  have bits (a : ℕ) : n^a ≤ 2^(a*logWidth n) := by
    rw [Nat.mul_comm a, Nat.pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self.le _
  refine ⟨?_,?_,?_⟩
  · apply lt_of_lt_of_le _ (bits 12)
    have z := Nat.pow_le_pow_left n2 10
    rw [show 12=10+2 by decide,Nat.pow_add]
    have gt : 364 < n^10 := by omega
    rw [show clock (4*n^2)=364*n^2 by unfold clock;ring]
    exact Nat.mul_lt_mul_of_pos_right gt (Nat.pow_pos (by omega))
  · apply le_trans _ (bits (p+2))
    rw [Nat.pow_add,show 2*(2*n^p)=n^p*2^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n2 _)
  · apply le_trans _ (bits (p+20))
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul r
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left m 2)))).trans
    have six : 40 ≤ n^7 := by have := Nat.pow_le_pow_left n2 7;omega
    calc
      _ = 40*n^p*n^13 := by ring
      _ ≤ n^7*n^p*n^13 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ six)
      _ = n^(p+20) := by rw [←Nat.pow_add,←Nat.pow_add,show 7+p+13=p+20 by omega]

def plan44 (p n : ℕ) :=
  let q := radix 9 n
  let h := radix 3 (drawsAt p n)
  config (drawsAt p n) (q^3) h (q^6) (depth n) (q^5*h^3)

def plan45 (p n : ℕ) :=
  let q := radix 4 n
  let h := radix 4 (drawsAt p n)
  config (drawsAt p n) (q*h) h (q^3) (depth n) (q^2*h^4)

theorem enough {q h n : ℕ} (qp : 0<q) (hp : 0<h) (m : ℕ) : 0 < reserve (depth n) (q^m) h :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _)))
    (Nat.pow_pos qp)) hp

/-- Prescribed-time theorem for the two-bank grouped construction, with
all-tape worst-case accounting, current-root adjacency and explicit parameters. -/
theorem grouped44 (E : ℕ → Arc n) (p : ℕ) (large : 36*(p+256) ≤ n.log2) :
    let q := radix 9 n
    let h := radix 3 (drawsAt p n)
    Grant (plan44 p n) E (25*(q^6)^2*h^2) (trials p n) p := by
  intro q h
  obtain ⟨n2,qle,r,hq,a,_⟩ := room (k:=9) (j:=3) large (.inr rfl)
  obtain ⟨qp,nq,qn⟩ := radius (by omega : 0<n) (by decide : 0<9)
  have xp : 0 < drawsAt p n := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨hp,xh,_⟩ := radius xp (by decide : 0<3)
  obtain ⟨l,t,u⟩ := calibration n2 r (Nat.pow_le_pow_left qle 6)
  exact unlimited E (scale44 qp hp hq nq xh) (service44 qn a) l (enough qp hp 6) t u

theorem grouped45 (E : ℕ → Arc n) (p : ℕ) (large : 36*(p+256) ≤ n.log2) :
    let q := radix 4 n
    let h := radix 4 (drawsAt p n)
    Grant (plan45 p n) E (25*(q^3)^2*h^2) (trials p n) p := by
  intro q h
  obtain ⟨n2,qle,r,hq,_,a⟩ := room (k:=4) (j:=4) large (.inl rfl)
  obtain ⟨qp,nq,qn⟩ := radius (by omega : 0<n) (by decide : 0<4)
  have xp : 0 < drawsAt p n := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨hp,xh,_⟩ := radius xp (by decide : 0<4)
  have m : q^3 ≤ n^6 := (Nat.pow_le_pow_left qle 3).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨l,t,u⟩ := calibration n2 r m
  exact unlimited E (scale45 qp hp hq nq xh) (service45 qn a) l (enough qp hp 3) t u
end DynamicSpanners.Regroup.Link.Cycle
