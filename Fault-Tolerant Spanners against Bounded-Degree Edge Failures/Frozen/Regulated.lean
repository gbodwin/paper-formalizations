prelude
import Run

namespace Corrected
open JointCover ExactOrder
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {input H : List E} {vs : List V}
  {s f n a J k b x p L ell : Nat}

/-- Capping the hypothesis below its starting order by a vacuous threshold
forces the procedure to return the input in this range. -/
def effective (n start threshold : Nat) := if n < start then n+1 else 168*threshold

theorem threshold_skip {start threshold : Nat} (h : n < start) :
    skip n f s (effective n start threshold) := by
  right; right
  simp only [effective,h,↓reduceIte]
  have aux (p i : Nat) (hi : 0 < i) : n < overhead p (n+1)^i := by
    apply Nat.lt_of_lt_of_le (by unfold overhead; omega : n < overhead p (n+1))
    simpa using Nat.pow_le_pow_right (n := overhead p (n+1)) (by unfold overhead; omega) hi
  intro hc
  unfold fits at hc
  generalize ha : 2048*1 = t at hc
  exact Nat.not_le_of_lt (aux _ t (by omega)) hc

theorem factor_bound (hx : 0 < x) : coefficient (J*x) ≤ coefficient J * x^2050 := by
  have h : 2*(J*x+5) ≤ (2*(J+5))*x := by rw [Nat.mul_assoc,Nat.add_mul]; omega
  unfold coefficient
  generalize (2050 : Nat) = e
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h e)))
  rw [Nat.mul_pow (2*(J+5))]
  exact Nat.le_of_eq (by ac_rfl)

/-- A factor up to the s-th root of n^k in the degree multiplier is
allowed. The resulting constant in the size exponent is explicit. -/
theorem absorb (hx : 0 < x) (hp : x^s ≤ n^k)
    (hl : L ≤ J*(p+1)^a*x) (hb : b^s ≤ 1024^s*n^22) :
    ∃ y, y^s ≤ 1024^s*n^(22+2050*k) ∧
      size n f p b L ≤ coefficient J*f*n*y*(p+100)^((a+1)*2050+10) := by
  have h : L ≤ (J*x)*(p+1)^a := by rw [Nat.mul_right_comm]; exact hl
  refine ⟨b*x^2050,?_,?_⟩
  · generalize (2050 : Nat) = e
    rw [Nat.mul_pow,← Nat.pow_mul x,Nat.mul_comm e s,Nat.pow_mul,
      Nat.pow_add n,Nat.mul_comm e k,Nat.pow_mul n k,← Nat.mul_assoc]
    exact Nat.mul_le_mul hb (Nat.pow_le_pow_left hp e)
  · apply Nat.le_trans (uniform_loss h)
    apply Nat.mul_le_mul_right
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (factor_bound hx))))
    generalize (2050 : Nat) = e
    generalize coefficient J = C
    exact Nat.le_of_eq (by ac_rfl)

structure Schedule (offset : Nat → Nat) (threshold ell : Nat → Nat → Nat)
    (J a k : Nat) : Prop where
  positive : ∀ n s, 0 < s → 0 < ell n s
  envelope : ∀ n s, 0 < n → 0 < s → ∃ x, 0 < x ∧ x^s ≤ n^k ∧
    effective n (offset s) (threshold n s) ≤ J*(n.log2+2)^a*x
  rigid : ∀ n s, 0 < n → 0 < s → offset s ≤ n →
    Improvement n s (168*threshold n s) (ell n s)

variable {offset : Nat → Nat} {threshold limit : Nat → Nat → Nat}

theorem achieved (scheme : Schedule offset threshold limit J a k)
    (run : Run phys input vs f s (effective vs.length (offset s) (threshold vs.length s)) H)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hs : 0 < s) (hf : 0 < f) :
    H.Nodup ∧ FaultSpanner phys input H f (limit vs.length s) ∧
    ∃ y, y^s ≤ 1024^s*vs.length^(22+2050*k) ∧
      H.length ≤ coefficient J*f*vs.length*y*(vs.length.log2+101)^((a+1)*2050+10) := by
  refine ⟨run.distinct nd,run.stretch hv inj hf (scheme.positive _ _ hs) ?_,?_⟩
  · intro h
    have hn : 0 < vs.length := Nat.lt_of_lt_of_le hf
      (Nat.le_of_not_gt (fun h' => h (.inl h')))
    have ho : offset s ≤ vs.length := Nat.le_of_not_gt (fun h' => h (threshold_skip h'))
    simp only [effective,Nat.not_lt_of_ge ho,↓reduceIte]
    exact specialize (scheme.rigid _ _ hn hs ho)
  · obtain ⟨b,hb,hsize⟩ := run.cost hv nd inj hs hf
    by_cases hz : vs.length = 0
    · simp [size,hz] at hsize
      exact ⟨0,by rw [Nat.zero_pow hs]; exact Nat.zero_le _,by simp [hsize]⟩
    obtain ⟨x,hx,hp,hl⟩ := scheme.envelope _ _ (by omega : 0 < vs.length) hs
    obtain ⟨y,hy,hc⟩ := absorb (p := vs.length.log2+1) (f := f) hx hp hl hb
    exact ⟨y,hy,Nat.le_trans hsize hc⟩

theorem theorem_1_14 (scheme : Schedule offset threshold limit J a k)
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (nd : input.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hs : 0 < s) (hf : 0 < f) :
    let H := FDSpanner phys input f s (effective vs.length (offset s) (threshold vs.length s)) hv hn
    H.Nodup ∧ FaultSpanner phys input H f (limit vs.length s) ∧
    ∃ y, y^s ≤ 1024^s*vs.length^(22+2050*k) ∧
      H.length ≤ coefficient J*f*vs.length*y*(vs.length.log2+101)^((a+1)*2050+10) :=
  achieved scheme (produces _ _ _ _ _ hv hn) hv nd inj hs hf

theorem bounded_schedule {N A : Nat}
    (positive : ∀ n s, 0 < s → 0 < limit n s)
    (cutoff : ∀ s, 0 < s → offset s ≤ N)
    (bound : ∀ n s, 0 < n → 0 < s → offset s ≤ n →
      threshold n s ≤ A*(n.log2+2)^a)
    (rigid : ∀ n s, 0 < n → 0 < s → offset s ≤ n →
      Improvement n s (168*threshold n s) (limit n s)) :
    Schedule offset threshold limit (max N (168*A)) a 0 := by
  refine ⟨positive,?_,rigid⟩
  intro n s hn hs
  refine ⟨1,by decide,by simp,?_⟩
  rw [Nat.mul_one,effective]
  split
  next h =>
    have hle : n+1 ≤ N := Nat.le_trans h (cutoff s hs)
    exact Nat.le_trans (Nat.le_trans hle (Nat.le_max_left _ _))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  next h =>
    have hle := Nat.mul_le_mul_left 168 (bound n s hn hs (Nat.le_of_not_gt h))
    rw [← Nat.mul_assoc] at hle
    exact Nat.le_trans hle (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))

/-- When feeding the theorem an order-specific rigidity guarantee,
the log-degree coefficient and exponent can themselves be explicit. -/
theorem fixed_order (run : Run phys input vs f s L H)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hs : 0 < s) (hf : 0 < f) (he : 0 < ell)
    (hL : L ≤ J*(vs.length.log2+2)^a)
    (hi : Improvement vs.length s L ell) :
    H.Nodup ∧ FaultSpanner phys input H f ell ∧
    ∃ y, y^s ≤ 1024^s*vs.length^22 ∧
      H.length ≤ coefficient J*f*vs.length*y*(vs.length.log2+101)^((a+1)*2050+10) := by
  obtain ⟨y,hy,hc⟩ := run.cost hv nd inj hs hf
  exact ⟨run.distinct nd,run.stretch hv inj hf he (fun _ => specialize hi),y,hy,
    Nat.le_trans hc (uniform_loss (p := vs.length.log2+1) hL)⟩
end Corrected
