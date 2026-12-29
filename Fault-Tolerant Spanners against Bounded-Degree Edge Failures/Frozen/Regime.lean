prelude
import Uniform
namespace Uniform
open JointCover SparseHost Moving
variable {n u f p J a ell M z : Nat}

theorem square (hz : 4 ≤ z) : z*z ≤ 2^z := by
  induction hz with
  | refl => decide
  | @step z h ih =>
    rw [Nat.two_pow_succ,Nat.succ_mul,Nat.mul_succ]
    have hh := Nat.mul_le_mul_left z h
    have he : 4 ≤ z := h
    omega

/-- A sufficient explicit threshold, deliberately coarse. -/
theorem dominates (M a p : Nat) (h : M+a+4 ≤ p.log2) : M*p^a ≤ 2^p := by
  let z := p.log2
  have hz : M+a+4 ≤ z := h
  have hp : p ≠ 0 := by intro e; subst p; simp at h
  have h1 : M+(z+1)*a ≤ z*z := by
    have hs := Nat.mul_le_mul_left z hz
    rw [Nat.mul_add,Nat.mul_add] at hs
    rw [Nat.succ_mul]
    omega
  have h2 : M+(z+1)*a ≤ p :=
    Nat.le_trans h1 (Nat.le_trans (square (by omega)) (Nat.log2_self_le hp))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n := M)))
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := p))) a))
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h2

def root (p u : Nat) := 2^((p-1)/(20*u)+1)

theorem root_bounds (hu : 0 < u) (hp : 1 ≤ p) :
    2 ≤ root p u ∧ root p u ≤ 2^p ∧ 2^p ≤ root p u ^ (20*u) ∧
    root p u ^ (20*u) ≤ 2^(20*u)*2^(p-1) := by
  have ht : 0 < 20*u := by omega
  have lo := Nat.mul_div_le (p-1) (20*u)
  have hi : p-1 < ((p-1)/(20*u)+1)*(20*u) :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  unfold root
  rw [← Nat.pow_mul,← Nat.pow_add]
  refine ⟨?_,?_,?_,?_⟩
  · exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (Nat.succ_pos _)
  · apply Nat.pow_le_pow_right (by decide)
    have := Nat.div_le_self (p-1) (20*u)
    omega
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]
    omega

def Large (J a p : Nat) :=
  (168*J*9^a)^20 + a*20 + 4 ≤ p.log2 ∧ 672000^20 + 80 + 4 ≤ p.log2

theorem range_of_powers (hu : 0 < u) (hup : u ≤ p)
    (hf : 0 < f) (hfn : f ≤ n) (hn : n ≤ 2^p) (hJ : 0 < J)
    (h1 : (factor J a p)^20 ≤ 2^p) (h2 : (672000*p^4)^20 ≤ 2^p) :
    Range n f u p (root p u) J a := by
  obtain ⟨hr,hs,hb,_⟩ := root_bounds hu (Nat.le_trans hu hup)
  have aux (b : Nat) (h : b^20 ≤ 2^p) : b ≤ 2^p ∧ b ≤ root p u ^ u := by
    constructor
    · by_cases he : b = 0
      · simp [he]
      have hlo : b ≤ b^20 := by
        simpa using Nat.pow_le_pow_right (n := b) (by omega) (by decide : 1 ≤ 20)
      exact Nat.le_trans hlo h
    · apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
      rw [← Nat.pow_mul,Nat.mul_comm u]
      exact Nat.le_trans h hb
  exact ⟨hu,hup,hf,hfn,hr,Nat.le_trans hn hb,hn,hs,hJ,(aux _ h1).1,(aux _ h1).2,
    (aux _ h2).1,(aux _ h2).2⟩

theorem range_large (hu : 0 < u) (hup : u ≤ p)
    (hf : 0 < f) (hfn : f ≤ n) (hn : n ≤ 2^p) (hJ : 0 < J) (hl : Large J a p) :
    Range n f u p (root p u) J a := by
  apply range_of_powers hu hup hf hfn hn hJ
  · rw [factor,Nat.mul_pow 9 p,← Nat.mul_assoc J,← Nat.mul_assoc 168,
      Nat.mul_pow _ _ 20,← Nat.pow_mul]
    rw [← Nat.mul_assoc 168]
    exact dominates _ _ _ hl.1
  · rw [Nat.mul_pow,← Nat.pow_mul]
    exact dominates _ _ _ hl.2

theorem integer_root (hn : 0 < n) (hu : 0 < u) :
    (root (n.log2+1) u ^ 10)^(2*u) ≤ 1024^(2*u) * n := by
  have h := (root_bounds hu (Nat.succ_pos n.log2)).2.2.2
  rw [← Nat.pow_mul,show 10*(2*u) = 20*u by omega,
    show 1024 = 2^10 by rfl,← Nat.pow_mul,show 10*(2*u) = 20*u by omega]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega)))

/-- Exact growing-parameter conditional theorem. p is the binary digit count.
The explicit power tests can be replaced by the sufficient Large threshold. -/
theorem growing {V E : Type} [DecidableEq V] [DecidableEq E] {vs : List V}
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hdigits : p = vs.length.log2+1) (hu : 0 < u) (hup : u ≤ p)
    (hf : 0 < f) (hfn : f ≤ vs.length) (hJ : 0 < J)
    (h1 : (factor J a p)^20 ≤ 2^p) (h2 : (672000*p^4)^20 ≤ 2^p)
    (he : 0 < ell) (hi : Improvement u J a ell) :
    ∃ H, H.length ≤ budgetCap vs.length f p (root p u) J a ∧
      (root p u ^ 10)^(2*u) ≤ 1024^(2*u)*vs.length ∧
      FaultSpanner phys input H f (outL u*(ell*outL u)) := by
  subst p
  have hr := range_of_powers hu hup hf hfn (Nat.le_of_lt Nat.lt_log2_self) hJ h1 h2
  obtain ⟨H,hl,hs⟩ := transfer phys input hv hn inj loopless hr he hi
  exact ⟨H,hl,integer_root (Nat.lt_of_lt_of_le hf hfn) hu,hs⟩

/-- The matching obstruction can meet any fixed logarithmic loss at this
same slack and threshold exponent. Constants can even be chosen per u. -/
theorem general_floor {k B s t : Nat} (hs : 6*B+4 ≤ s) (hk : 4*(k+1) ≤ t)
    (hi : ∀ N r d : Nat, N ≤ r^t → J*(N.log2+2)^a * r * 168 ≤ d →
      Rigid N d s 168 ell) : B^k ≤ ell := by
  let m := J*(t+2)^a*168 + (B + 3)
  let b := 2^(m+a+4)
  let r := 2^b
  let d := r^2
  let N := d^(2*(k+1))
  have ht : 0 < b := Nat.two_pow_pos _
  have ht' : m+a+4 ≤ b.log2 := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.lt_irrefl b ((Nat.log2_lt (Nat.ne_of_gt ht)).mp h)
  have hr : 0 < r := Nat.two_pow_pos _
  have hdom : m*b^a ≤ r := dominates m a b ht'
  have hf : B+3 ≤ d := by
    have h1 : B+3 ≤ m := Nat.le_add_left _ _
    have h2 : m ≤ m*b^a := Nat.le_mul_of_pos_right _ (Nat.pow_pos ht)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans hdom
      (by unfold d; rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hr)))
  have hN : N ≤ r^(t) := by
    unfold N d
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hr (by omega)
  have hlg : N.log2+2 ≤ (t+2)*b := by
    have h : N ≤ 2^((t)*b) := by
      rw [Nat.mul_comm,Nat.pow_mul]
      exact hN
    have h' := log_bound h
    rw [Nat.add_mul]; omega
  have hmin : J*(N.log2+2)^a * r * 168 ≤ d := by
    have h1 : J*(N.log2+2)^a * 168 ≤ r := by
      apply Nat.le_trans _ hdom
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
        (Nat.pow_le_pow_left hlg a)))
      rw [Nat.mul_pow,← Nat.mul_assoc J,Nat.mul_right_comm _ (b^a)]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right r h1) (by rw [show d = r*r from Nat.pow_two r]; exact Nat.le_refl _)
  exact Tree.lc_lower (k := k) hf hs (hi N r d hN hmin)

theorem rigidity_floor (hu : 0 < u) (hi : Improvement u J a ell) :
    outL u ^ (10*u) ≤ ell :=
  general_floor (J := J) (a := a) (t := 45*u) (s := 6*outL u+4)
    (Nat.le_refl _) (by omega) (fun N r d => hi N r d 168 (by decide))
end Uniform
