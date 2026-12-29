import Empirical.Power
noncomputable section
namespace PolynomialVFT.Empirical
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V] {f k : ℕ} [NeZero f]

theorem volume {I : Type} [Fintype I] (S : I → Finset V) :
    ∑ i, (S i).card = ∑ v : V, co S {v} := by
  simpa [mass] using (mass_eq S ∅).symm

theorem mean (V : Type) [DecidableEq V] [Fintype V] (f : ℕ) [NeZero f] :
    (2*f)*(∑ u : Draw V f, (sample u).card) = Fintype.card V*Fintype.card (Draw V f) := by
  rw [volume (sample (f:=f) (V:=V)),mul_sum]
  have hh (u : V) (_ : u ∈ univ) :
      2*f*co sample ({u} : Finset V) (I:=Draw V f) = Fintype.card (Draw V f) := by
    simpa [co] using joint_prob (f:=f) ({u} : Finset V)
  rw [sum_congr rfl hh,sum_const,card_univ,smul_eq_mul]

def frequent (x : Batch V f (rounds V f)) :=
  ∀ v : V, 1024*f^2*logs V ≤ co (sample ∘ x) {v}

theorem frequent_whp (V : Type) [DecidableEq V] [Fintype V] (f : ℕ) [NeZero f] :
    WHP (Fintype.card V^6) (frequent (V:=V) (f:=f)) := by
  let d := 1024*f^2*logs V
  let P := fun v : V => fun x : Batch V f (rounds V f) => co (sample ∘ x) {v} < d
  have hf := NeZero.pos f
  have ht : Fintype.card V^6*(univ : Finset V).card ≤ 2^logs V := by
    rw [card_univ,← pow_succ]
    have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)).le
    apply le_trans (Nat.pow_le_pow_left hh _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold logs depth;omega)
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (union_bound univ P _ _ (by positivity) ht ?_)
  · intro x hx
    unfold frequent at hx
    push Not at hx
    obtain ⟨v,hv⟩ := hx
    exact ⟨v,mem_univ _,hv⟩
  intro v _
  exact reuse_lower (fun r : Draw V f => ({v}:Finset V) ⊆ sample r)
    (2*f) d (logs V) _ (by unfold d rounds amount;ring) (by omega)
    (by simpa using (joint_prob (f:=f) ({v} : Finset V)).ge)
    (Nat.le_mul_of_pos_left _ (by positivity))

def total (x : Batch V f (rounds V f)) := ∑ i, (sample (x i)).card

theorem scale (hf : f ≤ Fintype.card V) {x : Batch V f (rounds V f)}
    (hl : loads x) (hb : frequent x) :
    Fintype.card V * amount f (rounds V f) ≤ 8*f*total x ∧
    f*total x ≤ 12*Fintype.card V*amount f (rounds V f) := by
  have h1 := sum_le_sum (s:=univ) fun v _ => hb v
  have h2 := sum_le_sum (s:=univ) fun v _ => (random_profile hf hl).vertex v
  rw [sum_const,card_univ,smul_eq_mul,← volume] at h1 h2
  refine ⟨le_trans ?_ (Nat.mul_le_mul_left (8*f) h1),
    (Nat.mul_le_mul_left f h2).trans ?_⟩ <;> unfold rounds amount <;> exact le_of_eq (by ring)

/-- A joint event for the empirical distribution. Both the mean and the
fractional moment range only over the indices of the realized batch. -/
def controlled (k : ℕ) (x : Batch V f (rounds V f)) :=
  let n := Fintype.card V
  let m := amount f (rounds V f)
  n*m ≤ 8*f*total x ∧ f*total x ≤ 12*n*m ∧
  ∑ i, ((sample (x i)).card:ℝ)^exponent k ≤ 13*m*((n:ℝ)/f)^exponent k

theorem empirical (hf : f ≤ Fintype.card V) (hk : 1 ≤ k) (hn : 2 ≤ Fintype.card V) :
    WHP (Fintype.card V) (controlled (V:=V) (f:=f) k) := by
  let bad := fun x : Batch V f (rounds V f) => ¬loads x ∨ ¬frequent x
  have hb : Fintype.card V^6*count bad ≤ 2*Fintype.card (Batch V f (rounds V f)) := by
    apply le_trans (Nat.mul_le_mul_left _ (count_or _ _))
    rw [mul_add,two_mul (Fintype.card (Batch V f (rounds V f)))]
    exact Nat.add_le_add (loads_whp f) (frequent_whp V f)
  have hc : count (fun x : Batch V f (rounds V f) => ¬controlled k x) ≤ count bad := by
    apply count_mono
    intro x hx
    by_contra hh
    simp only [bad,not_or,not_not] at hh
    exact hx ⟨(scale hf hh.1 hh.2).1,(scale hf hh.1 hh.2).2,batchPower hf hk hh.1⟩
  have hh : 2*Fintype.card V ≤ Fintype.card V^6 :=
    (Nat.mul_le_mul_right _ hn).trans (by rw [← pow_two];exact Nat.pow_le_pow_right (by omega) (by decide))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul hh hc).trans hb

omit [DecidableEq V] in
/-- The empirical exponent can also go outside the mean, with an
absolute loss. Denominators are cleared, so no empty average occurs. -/
theorem relative {x : Batch V f (rounds V f)} (hk : 1 ≤ k) (hc : controlled k x) :
    (∑ i, ((sample (x i)).card:ℝ)^exponent k) *
        (amount f (rounds V f):ℝ)^exponent k ≤
      832 * amount f (rounds V f) * (total x:ℝ)^exponent k := by
  let m := amount f (rounds V f)
  let n := Fintype.card V
  have hn : (n:ℝ)*m ≤ 8*f*total x := by exact_mod_cast hc.1
  have hf : (0:ℝ) < f := by exact_mod_cast NeZero.pos f
  have hl : (n:ℝ)/f*m ≤ 8*total x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hf]
    linarith
  have he : exponent k ≤ (↑(2:ℕ):ℝ) := by
    have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hh := (div_le_iff₀ (by linarith : 0 < (k:ℝ))).mpr (show (1:ℝ) ≤ 1*k by linarith)
    unfold exponent
    norm_num at hh ⊢
    linarith
  have hp : (8:ℝ)^exponent k ≤ 64 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) he).trans (by norm_num)
  have ht := Real.rpow_le_rpow (by positivity) hl (by unfold exponent;positivity : 0 ≤ exponent k)
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  refine (mul_le_mul_of_nonneg_right hc.2.2 (by positivity)).trans ?_
  change 13*(m:ℝ)*((n:ℝ)/f)^exponent k * (m:ℝ)^exponent k ≤ 832*m*(total x:ℝ)^exponent k
  nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) m)]

end PolynomialVFT.Empirical
