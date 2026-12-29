prelude
import Regime
namespace Aligned
open JointCover Host SparseHost Moving Uniform
variable {s J a ell n p u f : Nat}

/-- Slack s is unchanged. The quantifiers over graph order and logarithmic
losses matter. Only matching faults and conductance 1/168 are used. -/
def Hypothesis (s ell : Nat) :=
  ∃ J a : Nat, 0 < J ∧ ∀ N r d : Nat, N ≤ r^(92*s) →
    J*(N.log2+2)^a * r * 168 ≤ d → Rigid N d s 168 ell

theorem dominates_stretch (hu : 0 < u) (hs : 22*u ≤ s) (hi : Hypothesis s ell) :
    (outL u)^(40*u+2) ≤ ell := by
  obtain ⟨J,a,_,h⟩ := hi
  have hf : (u+2)^(504*u) ≤ ell := general_floor (by omega) (by omega) h
  have hb : outL u ≤ (u+2)^12 := by
    rw [(shape u).2,show 12 = 9+3 by rfl,Nat.pow_add]
    have hx := Nat.pow_le_pow_left (show 3 ≤ u+2 by omega) 9
    exact Nat.mul_le_mul (Nat.le_trans (by decide : 16000 ≤ 3^9) hx)
      (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_trans (Nat.pow_le_pow_left hb _)
  rw [← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hf

theorem padding (p : Nat) : 672000*(p+100)^4 ≤ 2^(p+100) := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [show p+1+100=p+100+1 by omega,Nat.two_pow_succ]
    have h := Nat.pow_le_pow_left (show (p+100+1)*10 ≤ (p+100)*11 by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow] at h
    omega

def rounds (p s : Nat) := min (s/22) p

theorem control (hp : p = n.log2+1) (hn : 0 < n) (hs : 22 ≤ s) :
    (root p (rounds p s)^10)^s ≤ 1024^s * n^22 := by
  let u := rounds p s
  have ht : 1 ≤ p := by omega
  by_cases h : p ≤ s/22
  · have he : rounds p s = p := Nat.min_eq_right h
    have hx : (p-1)/(20*p) = 0 := Nat.eq_zero_of_le_zero (by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 20*p)).mpr
        (show p-1 < 1*(20*p) by omega)
      omega)
    rw [he,root,hx]
    exact Nat.le_mul_of_pos_right (1024^s) (Nat.pow_pos hn)
  · have hu : u = s/22 := Nat.min_eq_left (by omega)
    have hu' : 0 < u := by omega
    have hb : s ≤ 44*u := by omega
    have hi : (root p u ^ 10)^(2*u) ≤ 1024^(2*u)*n := by
      rw [hp]; exact integer_root hn hu'
    apply (Nat.pow_le_pow_iff_left (by omega : 2*u ≠ 0)).mp
    have he (x : Nat) : (x^s)^(2*u) = (x^(2*u))^s := by
      rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm]
    rw [he,Nat.mul_pow,he,← Nat.pow_mul n]
    apply Nat.le_trans (Nat.pow_le_pow_left hi s)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))

theorem same_slack {V E : Type} [DecidableEq E] [DecidableEq V] {vs : List V}
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hp : p = vs.length.log2+1) (hs : 22 ≤ s)
    (hf : 0 < f) (hfn : f ≤ vs.length) (hi : Hypothesis s ell) :
    ∃ (b : Nat) (H : List E), b^s ≤ 1024^s * vs.length^22 ∧
      H.length ≤ (200*1600*883*672000)*f*vs.length*b*168^10*(p+100)^10 ∧
      FaultSpanner phys input H f ell := by
  let u := rounds p s
  let r := root p u
  let m := r*168
  have ht : 1 ≤ p := by omega
  have hu : 0 < u := by unfold u rounds; omega
  have hup : u ≤ p := Nat.min_le_right _ _
  have hsu : 22*u ≤ s := by have h : u ≤ s/22 := Nat.min_le_left _ _; omega
  obtain ⟨hr,hr',hrn,_⟩ := root_bounds hu ht
  have hn' : vs.length ≤ 2^p := by rw [hp]; exact Nat.le_of_lt Nat.lt_log2_self
  have hrm : r ≤ m := Nat.le_mul_of_pos_right _ (by decide)
  have hm : 1 < m := Nat.le_trans hr hrm
  have hmp : m ≤ (2^(p+100))^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans hr' (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.le_trans (by decide : 168 ≤ 2^100) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hc := (c_bound (by omega : 1 ≤ p+100) hu (by omega)
    (Nat.le_trans hn' (Nat.pow_le_pow_right (by decide) (by omega))) hfn hmp (padding p)).1
  have hb := size_estimate (J := 1) (a := 0) (r := r) hm hf hu (by omega) rfl hc
  obtain ⟨H,hl,hsp⟩ := Transfer.finite_spanner phys input hv hn inj loopless hm hu
    (Nat.le_trans (Nat.le_trans hn' hrn) (Nat.pow_le_pow_left hrm _)) hf
  refine ⟨r^10,H,control hp (Nat.lt_of_lt_of_le hf hfn) hs,Nat.le_trans hl hb,hsp.1,?_⟩
  intro F hF hd x y l hw
  exact enlarge (fun _ h => h) (Nat.mul_le_mul_left l (dominates_stretch hu hsu hi))
    (hsp.2 F hF hd x y l hw)

end Aligned
namespace Aligned
open JointCover Host SparseHost Moving Uniform
variable {s ell f : Nat}

/-- All positive slack and fault parameters. The bound b ≤ 1024 n^(22/s)
is written without real powers. -/
theorem all_sizes {V E : Type} [DecidableEq E] [DecidableEq V] {vs : List V}
    (phys : E → V × V) (input : List E) (nd : input.Nodup)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hs : 0 < s) (hf : 0 < f) (he : 0 < ell) (hi : Hypothesis s ell) :
    ∃ (b : Nat) (H : List E), b^s ≤ 1024^s * vs.length^22 ∧
      H.length ≤ (200*1600*883*672000)*f*vs.length*b*168^10*(vs.length.log2+1+100)^10 ∧
      FaultSpanner phys input H f ell := by
  by_cases h : 22 ≤ s ∧ f ≤ vs.length
  · exact same_slack phys input hv hn inj loopless rfl h.1 hf h.2 hi
  let n := vs.length
  have hb : ∃ b : Nat, b^s ≤ 1024^s*n^22 ∧ n ≤ f*b := by
    by_cases hz : n = 0
    · exact ⟨0,by simp [hz,Nat.ne_of_gt hs],by simp [hz]⟩
    have hn' : 0 < n := by omega
    by_cases hsmall : s ≤ 22
    · exact ⟨n,Nat.le_trans (Nat.pow_le_pow_right hn' hsmall)
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))),Nat.le_mul_of_pos_left _ hf⟩
    · have hlo : n ≤ f := Nat.le_of_not_gt (fun he => h ⟨by omega,Nat.le_of_lt he⟩)
      exact ⟨1,by rw [Nat.one_pow]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hn'),
        by simpa⟩
  obtain ⟨b,hb,hlo⟩ := hb
  refine ⟨b,input,hb,?_,fun _ ha => ha,?_⟩
  · have hl := Nat.le_trans (simple_size hv inj input nd) (Nat.mul_le_mul_left n hlo)
    rw [← Nat.mul_assoc n,Nat.mul_comm n f] at hl
    apply Nat.le_trans hl
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by omega : 0 < vs.length.log2+1+100)))
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 168)))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  · intro F _ _ x y l hl
    exact enlarge (fun _ h => h) (Nat.le_mul_of_pos_right _ he) hl
end Aligned
