prelude
import Ceiling
namespace ExactOrder
open JointCover Host SparseHost Moving Uniform
variable {s ell n p L u f : Nat}

def loss (p L : Nat) := overhead p L ^ 2050

theorem loss_pos (p L : Nat) : 0 < loss p L :=
  by unfold loss; generalize (2050 : Nat) = z; exact Nat.pow_pos (by unfold overhead; omega)

theorem price (hn : 0 < n) (hp : p = n.log2+1) (hs : 22 ≤ s) (hu : 0 < u)
    (cap : overhead p L^(2048*u) ≤ n)
    (stop : u = s/22 ∨ n < overhead p L^(2048*(u+1))) :
    ∃ b, b^s ≤ 1024^s*n^22 ∧ root p u ^ 10 ≤ b*loss p L := by
  rcases stop with he | he
  · have eq : Aligned.rounds p s = u :=
      (Nat.min_eq_left (show s/22 ≤ p by rw [← he]; exact cap_digits hp cap)).trans he.symm
    refine ⟨root p u ^ 10,?_,Nat.le_mul_of_pos_right _ (loss_pos p L)⟩
    have h := Aligned.control hp hn hs
    rwa [eq] at h
  · exact ⟨1024,Nat.le_mul_of_pos_right _ (Nat.pow_pos hn),
      by have h := capped_price hn hp hu (by unfold overhead; omega) he
         unfold loss
         generalize (2050 : Nat) = z at h ⊢
         exact h⟩

def size (n f p b L : Nat) :=
  (200*1600*883*672000)*f*n*(b*loss p L)*168^10*(p+100)^10

theorem fits_full {b : Nat} (h : n ≤ f*(b*loss p L)) :
    n*n ≤ size n f p b L := by
  have hl := Nat.mul_le_mul_left n h
  rw [← Nat.mul_assoc n,Nat.mul_comm n f] at hl
  apply Nat.le_trans hl
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < p+100)))
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 168)))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))

theorem sparse {V E : Type} [DecidableEq E] [DecidableEq V] {vs : List V}
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hp : p = vs.length.log2+1) (hs : 22 ≤ s) (hf : 0 < f) (hfn : f ≤ vs.length)
    (hu : 0 < u) (hsu : 22*u ≤ s)
    (cap : overhead p L^(2048*u) ≤ vs.length)
    (stop : u = s/22 ∨ vs.length < overhead p L^(2048*(u+1)))
    (hi : Hypothesis vs.length s L ell) :
    ∃ b H, b^s ≤ 1024^s * vs.length^22 ∧ H.length ≤ size vs.length f p b L ∧
      FaultSpanner phys input H f ell := by
  let r := root p u
  let m := r*168
  have ht : 1 ≤ p := by omega
  have hup := cap_digits hp cap
  obtain ⟨hr,hr',hrn,_⟩ := root_bounds hu ht
  have hn' : vs.length ≤ 2^p := by rw [hp]; exact Nat.le_of_lt Nat.lt_log2_self
  have hrm : r ≤ m := Nat.le_mul_of_pos_right _ (by decide)
  have hm : 1 < m := Nat.le_trans hr hrm
  have hmp : m ≤ (2^(p+100))^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans hr' (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.le_trans (by decide : 168 ≤ 2^100) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hc := (c_bound (by omega : 1 ≤ p+100) hu (by omega)
    (Nat.le_trans hn' (Nat.pow_le_pow_right (by decide) (by omega))) hfn hmp (Aligned.padding p)).1
  have hb := size_estimate (J := 1) (a := 0) (r := r) hm hf hu (by omega) rfl hc
  obtain ⟨H,hl,hsp⟩ := Transfer.finite_spanner phys input hv hn inj loopless hm hu
    (Nat.le_trans (Nat.le_trans hn' hrn) (Nat.pow_le_pow_left hrm _)) hf
  have hpos := Nat.lt_of_lt_of_le hf hfn
  obtain ⟨b,hb',hprice⟩ := price hpos hp hs hu cap stop
  refine ⟨b,H,hb',Nat.le_trans hl (Nat.le_trans hb ?_),hsp.1,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprice))
  · intro F hF hd x y l hw
    exact enlarge (fun _ h => h) (Nat.mul_le_mul_left l (pointwise_stretch hpos hu hup hsu cap hi))
      (hsp.2 F hF hd x y l hw)

/-- Same order n and slack s in the rigidity premise and spanner result.
No monotonicity, larger or smaller orders, or uniformity of ell are assumed. -/
theorem pointwise {V E : Type} [DecidableEq E] [DecidableEq V] {vs : List V}
    (phys : E → V × V) (input : List E) (nd : input.Nodup)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hs : 0 < s) (hf : 0 < f) (he : 0 < ell) (hi : Hypothesis vs.length s L ell) :
    ∃ b H, b^s ≤ 1024^s * vs.length^22 ∧
      H.length ≤ size vs.length f (vs.length.log2+1) b L ∧
      FaultSpanner phys input H f ell := by
  let n := vs.length
  let p := n.log2+1
  have full : (∃ b, b^s ≤ 1024^s*n^22 ∧ n ≤ f*(b*loss p L)) →
      ∃ b H, b^s ≤ 1024^s*n^22 ∧ H.length ≤ size n f p b L ∧
        FaultSpanner phys input H f ell := by
    rintro ⟨b,hb,hlo⟩
    refine ⟨b,input,hb,Nat.le_trans (simple_size hv inj input nd) (fits_full hlo),fun _ ha => ha,?_⟩
    intro F _ _ x y l hl
    exact enlarge (fun _ h => h) (Nat.le_mul_of_pos_right _ he) hl
  by_cases hz : n = 0
  · exact full ⟨0,by simp [hz,Nat.ne_of_gt hs],by simp [hz]⟩
  have hpos : 0 < n := by omega
  by_cases hsmall : s ≤ 22
  · exact full ⟨n,Nat.le_trans (Nat.pow_le_pow_right hpos hsmall)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))),
      Nat.le_trans (Nat.le_mul_of_pos_right _ (loss_pos p L)) (Nat.le_mul_of_pos_left _ hf)⟩
  have h1 : 1^s ≤ 1024^s*n^22 := by
    rw [Nat.one_pow]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hpos)
  by_cases hfn : f ≤ n
  · obtain ⟨u,hu,hcap,hstop⟩ := choose_depth hpos (overhead p L) (s/22)
    by_cases hu' : 0 < u
    · exact sparse phys input hv hn inj loopless (p := p) rfl (by omega) hf hfn hu'
        (by omega) hcap hstop hi
    · obtain rfl := (by omega : u = 0)
      have hn' : n < overhead p L ^ (2048*(0+1)) := hstop.resolve_left (by omega)
      have hle : n ≤ loss p L := by
        unfold loss
        apply Nat.le_trans (Nat.le_of_lt hn')
        generalize ha : 2048*(0+1) = x
        generalize hb : (2050 : Nat) = y
        exact Nat.pow_le_pow_right (by unfold overhead; omega) (by omega)
      exact full ⟨1,h1,by rw [Nat.one_mul]; exact Nat.le_trans hle (Nat.le_mul_of_pos_left _ hf)⟩
  · exact full ⟨1,h1,Nat.le_trans (Nat.le_of_not_ge hfn)
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (loss_pos p L)))⟩
end ExactOrder
namespace ExactOrder
variable {p J L a b n f : Nat}

def coefficient (J : Nat) :=
  (200*1600*883*672000) * (2*(J+5))^2050 * 168^10

theorem uniform_loss (hL : L ≤ J*(p+1)^a) :
    size n f p b L ≤ coefficient J * f*n*b*(p+100)^((a+1)*2050+10) := by
  have h1 : (p+1)^a ≤ (p+100)^(a+1) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) a) (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : p+5 ≤ (p+100)^(a+1) := Nat.le_trans (by omega : p+5 ≤ p+100)
    (by simpa using Nat.pow_le_pow_right (n := p+100) (by omega) (Nat.succ_pos a))
  have h3 : overhead p L ≤ 2*(J+5)*(p+100)^(a+1) := by
    rw [overhead,Nat.mul_assoc 2,Nat.add_mul]
    have := Nat.le_trans hL (Nat.mul_le_mul_left J h1)
    omega
  unfold size coefficient loss
  generalize (2050 : Nat) = z
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b (Nat.pow_le_pow_left h3 z)))))
  rw [Nat.mul_pow (2*(J+5)),Nat.pow_add (p+100) ((a+1)*z) 10,Nat.pow_mul (p+100) (a+1)]
  exact Nat.le_of_eq (by ac_rfl)

theorem uniform_pointwise {V E : Type} [DecidableEq E] [DecidableEq V] {vs : List V}
    {s ell : Nat} (phys : E → V × V) (input : List E) (nd : input.Nodup)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hs : 0 < s) (hf : 0 < f) (he : 0 < ell)
    (hi : Hypothesis vs.length s (168*J*(vs.length.log2+2)^a) ell) :
    ∃ b H, b^s ≤ 1024^s * vs.length^22 ∧
      H.length ≤ coefficient (168*J)*f*vs.length*b*(vs.length.log2+101)^((a+1)*2050+10) ∧
      JointCover.FaultSpanner phys input H f ell := by
  obtain ⟨b,H,hb,hl,hsp⟩ := pointwise phys input nd hv hn inj loopless hs hf he hi
  exact ⟨b,H,hb,Nat.le_trans hl (uniform_loss (J := 168*J) (a := a) (Nat.le_refl _)),hsp⟩
end ExactOrder
