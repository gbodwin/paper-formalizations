prelude
import Literal
namespace ExactOrder
open JointCover Moving

/-- One instance of the all-pairs rigidity premise of Theorem 1.12.
The fault degree here is one. The exponent test expresses the real
threshold L n^(1/(92s)) without rounding the root. -/
def Improvement (n s L ell : Nat) :=
  ∀ (X : Type) [DecidableEq X] (R M : X → X → Prop),
    Order R n → (∀ x y, R x y → R y x) → (∀ x, ¬ R x x) →
    (∀ x y, R x y → ∃ ns : List X, ns.Nodup ∧
      L^(92*s)*n ≤ ns.length^(92*s) ∧ ∀ z ∈ ns, R x z) →
    Expansion R (DegreeUnit R 1) 1 s 1 168 →
    Matching R M →
    ∀ x y t, Near R (fun _ => 0) t (x,y) → Survives R M (t*ell) x y

theorem specialize {n s L ell : Nat} (h : Improvement n s L ell) :
    Hypothesis n s L ell := by
  intro r d hr hd X dec R M ho hg hc hm x y he
  have deg : ∀ x y, R x y → ∃ ns : List X, ns.Nodup ∧
      L^(92*s)*n ≤ ns.length^(92*s) ∧ ∀ z ∈ ns, R x z := by
    intro x y hxy
    obtain ⟨ns,hn,hl,ha⟩ := hg.low x y hxy
    refine ⟨ns,hn,Nat.le_trans (Nat.mul_le_mul_left _ hr) ?_,ha⟩
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_trans hd hl) _
  have cut : Expansion R (DegreeUnit R 1) 1 s 1 168 := by
    intro D hu hl G hs w hw
    simpa using hc 1 (by decide) D hu hl G hs w hw
  have near : Near R (fun _ => 0) 1 (x,y) := by
    refine ⟨[(x,y)],.step (x,y),?_,by simp⟩
    intro e h'
    obtain rfl := List.mem_singleton.mp h'
    exact .inr (hm.sub _ _ he)
  simpa using h X R M ho hg.sym hg.irr deg cut hm x y 1 near

theorem theorem_1_14_numeric {V E : Type} [DecidableEq E] [DecidableEq V] {vs : List V}
    {s f ell J a : Nat} (phys : E → V × V) (input : List E) (nd : input.Nodup)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hs : 0 < s) (hf : 0 < f) (he : 0 < ell)
    (hi : Improvement vs.length s (168*J*(vs.length.log2+2)^a) ell) :
    ∃ b H, b^s ≤ 1024^s * vs.length^22 ∧
      H.length ≤ coefficient (168*J)*f*vs.length*b*(vs.length.log2+101)^((a+1)*2050+10) ∧
      FaultSpanner phys input H f ell :=
  uniform_pointwise phys input nd hv hn inj loopless hs hf he (specialize hi)

/-- If the coefficient may be arbitrarily large at each order then the
pointwise rigidity assumption can be empty, even at ell = 1. -/
theorem vacuous {n s L ell : Nat} (hn : 0 < n) (hs : 0 < s) (hL : n < L) :
    Improvement n s L ell := by
  intro X dec R M ho sym _ hd
  obtain ⟨vs,_,hl,hm⟩ := ho
  obtain ⟨x,hx⟩ : ∃ x, x ∈ vs := by
    cases vs with
    | nil => simp at hl; omega
    | cons x _ => exact ⟨x,List.mem_cons_self⟩
  obtain ⟨y,hy⟩ := (hm x).mp hx
  obtain ⟨ns,hnd,hb,ha⟩ := hd x y hy
  have hle := hnd.length_le_of_subset (l₂ := vs) (fun z hz => (hm z).mpr ⟨x,sym _ _ (ha z hz)⟩)
  have hpow := Nat.le_trans (Nat.le_mul_of_pos_right _ hn) hb
  have h := (Nat.pow_le_pow_iff_left (by omega : 92*s ≠ 0)).mp hpow
  omega
end ExactOrder
