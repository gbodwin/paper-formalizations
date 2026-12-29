prelude
import Rigidity

namespace Uniform
open JointCover Fabric Host Transfer Traces Ports SparseHost Moving Bounds
variable {u p m f r n J a ell z y : Nat}

def auxN (n m c D : Nat) := n*n*2+n*n*(m*c)*(D+1)
def factor (J a p : Nat) := 168 * (J * (9*p)^a)

/-- One fixed tradeoff parameter u. All graph orders and conductances share
one bound ell. N ≤ r^(45u) represents an upper integer root. -/
def Improvement (u J a ell : Nat) :=
  ∀ N r d K : Nat, 0 < K → N ≤ r^(45*u) →
    J*(N.log2+2)^a * r * K ≤ d → Rigid N d (6*outL u+4) K ell

theorem log_bound {x k : Nat} (h : x ≤ 2^k) : x.log2 ≤ k := by
  by_cases hx : x = 0
  · subst x; exact Nat.zero_le _
  · have h' := Nat.le_trans (Nat.log2_self_le hx) h
    exact Nat.le_of_not_gt (fun h => Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) h) h')

theorem budget_eq (u f m z : Nat) :
    Bounds.budget (overlapCap m u) f m u z =
    200*u^2*m^4 * max (m^4) (f*m*(z*cost u)) := by
  unfold Bounds.budget overlapCap target demand
  rw [← Nat.pow_add,show 2+2 = 4 by rfl,← Nat.mul_assoc f m]
  generalize max (m^4) (f*m*(z*cost u)) = x
  rw [show x*2+x*2=x*4 by omega,Nat.pow_two,depth,
      show 200 = 5*2*5*4 by rfl]
  ac_rfl

theorem shape (u : Nat) : hops u = 1600*u^2 ∧ outL u = 16000*u^3 := by
  have h : hops u = 1600*u^2 := by
    unfold hops span radius scales depth
    rw [← Nat.two_mul,Nat.pow_two,show 1600 = 2*20*8*5 by rfl]
    ac_rfl
  refine ⟨h,?_⟩
  rw [outL,h,depth,Nat.pow_succ u 2,show 16000 = 2*5*1600 by rfl]
  ac_rfl

theorem pass_bound (hp : 1 ≤ p) (hn : n ≤ 2^p) (hf : f ≤ n)
    (hm : m ≤ (2^p)^2) (hu : 0 < u) (hD : outL u ≤ 2^p) :
    passes n f m u ≤ 42*p := by
  let x := 2^p
  have hx : 0 < x := Nat.two_pow_pos _
  have hb : 200*u^2 ≤ x := by
    rw [(shape u).2,Nat.pow_succ] at hD
    have h : 16000*u^2 ≤ 16000*(u^2*u) := Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ hu)
    change _ ≤ 2^p
    omega
  have hh : m^4 ≤ x^8 := by
    have h := Nat.pow_le_pow_left hm 4
    rw [← Nat.pow_mul] at h
    exact h
  have hc : f*m*(hops u*cost u) ≤ x^8 := by
    rw [Nat.mul_comm (hops u)]
    have h : f*m*outL u ≤ x*x^2*x := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_trans hf hn) hm) hD
    apply Nat.le_trans h
    rw [Nat.mul_comm x (x^2),← Nat.pow_succ,← Nat.pow_succ]
    exact Nat.pow_le_pow_right hx (by decide)
  have hl : n * Bounds.budget (overlapCap m u) f m u (hops u) ≤ 2^(18*p) := by
    rw [budget_eq]
    apply Nat.le_trans (Nat.mul_le_mul hn
      (Nat.mul_le_mul (Nat.mul_le_mul hb hh) (Nat.max_le.mpr ⟨hh,hc⟩)))
    change x*(x*x^8*x^8) ≤ _
    rw [Nat.mul_comm 18,Nat.pow_mul]
    change _ ≤ x^18
    rw [Nat.mul_comm x (x^8),← Nat.pow_succ,← Nat.pow_add,Nat.mul_comm,← Nat.pow_succ]
    exact Nat.le_refl _
  have h := log_bound hl
  unfold passes iterations
  omega

theorem aux_bound {c D i : Nat} (hy : 2 ≤ y) (hn : n ≤ y^i) (hm : m ≤ y^2)
    (hc : c ≤ y) (hl : D+1 ≤ y) : auxN n m c D ≤ y^(i+i+5) := by
  have h1 : m*c*(D+1) ≤ y^4 := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hm hc) hl)
    rw [← Nat.pow_succ,← Nat.pow_succ]
    exact Nat.le_refl _
  have h2 : 2+m*c*(D+1) ≤ y^5 := by
    have ha : 2 ≤ y^4 := Nat.le_trans hy (by
      simpa using Nat.pow_le_pow_right (n := y) (by omega) (by decide : 1 ≤ 4))
    rw [Nat.pow_succ y 4]
    have hb := Nat.mul_le_mul_left (y^4) hy
    omega
  rw [auxN,Nat.mul_assoc (n*n) (m*c),← Nat.mul_add,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul hn hn) h2

theorem qualifies (hi : Improvement u J a ell)
    (hp : 1 ≤ p) (hu : 0 < u) (hr : 2 ≤ r)
    (hrn : n ≤ r^(20*u)) (hn : n ≤ 2^p)
    (hm : m = r * factor J a p)
    (hm1 : m ≤ (2^p)^2) (hm2 : factor J a p ≤ r^u)
    {c : Nat} (hc : 0 < c)
    (hc1 : c ≤ 2^p) (hc2 : c ≤ r^u)
    (hl1 : outL u+1 ≤ 2^p) (hl2 : outL u+1 ≤ r^u) :
    Rigid (auxN n m c (outL u)) (m*c) (6*outL u+4) (144+24*c) ell := by
  have hx : 2 ≤ 2^p := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hp
  have hy : r ≤ r^u := by
    simpa using Nat.pow_le_pow_right (n := r) (by omega) (show 1 ≤ u from hu)
  have hN : auxN n m c (outL u) ≤ 2^(7*p) := by
    rw [Nat.mul_comm 7,Nat.pow_mul]
    apply aux_bound (i := 1) hx _ hm1 hc1 hl1
    simpa
  have hN' : auxN n m c (outL u) ≤ r^(45*u) := by
    rw [Nat.mul_comm 45,Nat.pow_mul]
    apply aux_bound (i := 20) (Nat.le_trans hr hy) _ _ hc2 hl2
    · rwa [← Nat.pow_mul,Nat.mul_comm u]
    · rw [hm,Nat.pow_two]
      exact Nat.mul_le_mul hy hm2
  apply hi _ r _ _ (by omega) hN'
  have hlog : (auxN n m c (outL u)).log2+2 ≤ 9*p := by
    have := log_bound hN
    omega
  have hw : 144+24*c ≤ 168*c := by omega
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right r
    (Nat.mul_le_mul_left J (Nat.pow_le_pow_left hlog a))) hw)
  rw [hm,factor]
  exact Nat.le_of_eq (by ac_rfl)

theorem c_bound (hp : 1 ≤ p) (hu : 0 < u) (hu' : u ≤ p)
    (hn : n ≤ 2^p) (hf : f ≤ n) (hm : m ≤ (2^p)^2)
    (hs : 672000*p^4 ≤ 2^p) :
    outC n f m u ≤ 672000*p^4 ∧ outL u+1 ≤ 672000*p^4 := by
  have h : outL u ≤ 16000*p^3 := by
    rw [(shape u).2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' _)
  have hl : outL u+1 ≤ 672000*p^4 := by
    have h1 : 1 ≤ p^3 := Nat.pow_pos hp
    have h2 : p^3 ≤ p^4 := Nat.pow_le_pow_right hp (by decide)
    omega
  have ht := pass_bound hp hn hf hm hu (by omega : outL u ≤ 2^p)
  refine ⟨?_,hl⟩
  have he : outC n f m u = passes n f m u * outL u := by
    unfold outC congestion cost outL; ac_rfl
  rw [he]
  apply Nat.le_trans (Nat.mul_le_mul ht h)
  rw [Nat.pow_succ p 3,show 672000 = 42*16000 by rfl]
  exact Nat.le_of_eq (by ac_rfl)

def budgetCap (n f p r J a : Nat) :=
  (200*1600*883*672000) * f * n * r^10 * (factor J a p)^10 * p^10

theorem size_estimate (hm : 1 < m) (hf : 0 < f) (hu : 0 < u) (hup : u ≤ p)
    (hmr : m = r*factor J a p)
    (hc : outC n f m u ≤ 672000*p^4) :
    sparsity n f m u ≤ budgetCap n f p r J a := by
  have h1 : (scales u+1)*(scales u+1)*(2*m*m)+1 ≤ 883*u^2*m^2 := by
    have hx : 20*u+1 ≤ 21*u := by omega
    have h0 : 0 < u^2*m^2 := Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos (by omega))
    have hl := Nat.mul_le_mul_right (2*m*m) (Nat.mul_le_mul hx hx)
    have hz : 21*u*(21*u)*(2*m*m) = 882*(u^2*m^2) := by
      rw [Nat.pow_two,Nat.pow_two,show 882=21*21*2 by rfl]; ac_rfl
    rw [hz] at hl
    unfold scales
    rw [Nat.mul_assoc 883]
    omega
  have hw : capacity n f m u ≤
      200*u^2*m^4*(f*m^4*(672000*p^4)) := by
    rw [capacity,budget_eq]
    apply Nat.mul_le_mul_left
    apply Nat.max_le.mpr
    constructor
    · have h2 : 0 < 672000*p^4 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ hf) (Nat.le_mul_of_pos_right _ h2)
    · have h3 : m ≤ m^4 := by
        simpa using Nat.pow_le_pow_right (n := m) (by omega) (by decide : 1 ≤ 4)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) hc
  rw [size_formula,(shape u).1]
  apply Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hw)) h1)
  have he : n*(200*u^2*m^4*(f*m^4*(672000*p^4)))*(1600*u^2)*(883*u^2*m^2) =
      (200*1600*883*672000)*f*n*m^10*(u^6*p^4) := by
    rw [show m^10 = m^4*m^4*m^2 by rw [← Nat.pow_add,← Nat.pow_add],
      show u^6 = u^2*u^2*u^2 by rw [← Nat.pow_add,← Nat.pow_add]]
    ac_rfl
  rw [he]
  apply Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right (p^4) (Nat.pow_le_pow_left hup 6)))
  rw [← Nat.pow_add,hmr,Nat.mul_pow,budgetCap,Nat.mul_assoc _ (r^10) ((factor J a p)^10)]
  exact Nat.le_refl _

structure Range (n f u p r J a : Nat) : Prop where
  positive : 0 < u
  growing : u ≤ p
  faults : 0 < f
  feasible : f ≤ n
  root : 2 ≤ r
  fit : n ≤ r^(20*u)
  bits : n ≤ 2^p
  small : r ≤ 2^p
  constant : 0 < J
  first : factor J a p ≤ 2^p
  second : factor J a p ≤ r^u
  third : 672000*p^4 ≤ 2^p
  fourth : 672000*p^4 ≤ r^u

theorem transfer {V E : Type} [DecidableEq V] [DecidableEq E] {vs : List V}
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (h : Range vs.length f u p r J a)
    (he : 1 ≤ ell) (hi : Improvement u J a ell) :
    ∃ H, H.length ≤ budgetCap vs.length f p r J a ∧
      FaultSpanner phys input H f (outL u*(ell*outL u)) := by
  let m := r * factor J a p
  have hp := Nat.le_trans h.positive h.growing
  have hf : 0 < factor J a p := Nat.mul_pos (by decide)
    (Nat.mul_pos h.constant (Nat.pow_pos (Nat.mul_pos (by decide) hp)))
  have hr : r ≤ m := Nat.le_mul_of_pos_right _ hf
  have hm := Nat.le_trans h.root hr
  have hm' : m ≤ (2^p)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul h.small h.first
  obtain ⟨hc,hD⟩ := c_bound hp h.positive h.growing h.bits h.feasible hm' h.third
  have hc0 := (positive (n := vs.length) (f := f) (m := m) h.positive).1
  have hw := qualifies hi hp h.positive h.root h.fit h.bits (m := m) rfl hm' h.second hc0
    (Nat.le_trans hc h.third) (Nat.le_trans hc h.fourth)
    (Nat.le_trans hD h.third) (Nat.le_trans hD h.fourth)
  obtain ⟨H,hl,hs⟩ := lc_spanner phys input hv hn inj loopless hm h.positive
    (Nat.le_trans h.fit (Nat.pow_le_pow_left hr _)) h.faults he hw
  exact ⟨H,Nat.le_trans hl (size_estimate hm h.faults h.positive h.growing rfl hc),hs⟩
end Uniform
