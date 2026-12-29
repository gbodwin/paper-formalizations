import Schedule
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime


/-- The abstract fresh-coin bound keeps the number of actual host tests visible.
This includes any source front end satisfying the displayed Cover contract. -/
theorem ideal_failure (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hb : Cover G A H q T) (hf : 2*f ≤ q) (ha : 0 < a) (ht' : 1 < t)
    (ho : Order w A es)
    (hw : (totalWeight w H:ℝ) ≤ 6*(minimumPreserverWeight G w A q:ℝ)) :
    let l := remaining es H
    (productLaw (batch m q a f)).prob (fun x =>
      ¬Result G w A q f t (H ∪ (execute d r b f a T l x).toFinset)) ≤
      ((l.length*(q+1):ℕ):ℝ)*(2*Real.exp (-(a:ℝ)/128)) := by
  intro l
  have hs : ∀ j ∈ l, j ∈ A ∧ j ∉ H := by
    intro j hj
    obtain ⟨he,hne⟩ := List.mem_filter.mp hj
    exact ⟨(ho.mem _).mp he,of_decide_eq_true hne⟩
  rw [Nat.cast_mul,mul_assoc]
  apply le_trans _ (adaptive hd hr ht hb hf ha ht'.le hs)
  exact Law.prob_mono _ (fun _ h hh => h (result hb ho ht' hf hw hh))

theorem log_schedule {s k : ℕ} (hn : 2 ≤ n)
    (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hb : Cover G A H q T) (hf : 2*f ≤ q) (ht' : 1 < t)
    (ho : Order w A es)
    (hw : (totalWeight w H:ℝ) ≤ 6*(minimumPreserverWeight G w A q:ℝ))
    (hcount : (remaining es H).length*(q+1) ≤ n^k)
    (ha : 0 < a) (hlog : 128*((s+k+1:ℕ):ℝ)*Real.log n ≤ a) :
    let l := remaining es H
    (productLaw (batch m q a f)).prob (fun x =>
      ¬Result G w A q f t (H ∪ (execute d r b f a T l x).toFinset)) ≤ ((n:ℝ)^s)⁻¹ := by
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have he : Real.exp (-(a:ℝ)/128) ≤ ((n:ℝ)^(s+k+1))⁻¹ := by
    calc
      _ ≤ Real.exp (-((s+k+1:ℕ):ℝ)*Real.log n) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp]
  refine (ideal_failure hd hr ht hb hf ha ht' ho hw).trans ?_
  have hc : (((remaining es H).length*(q+1):ℕ):ℝ) ≤ (n:ℝ)^k := by exact_mod_cast hcount
  calc
    _ ≤ (n:ℝ)^k*(2*((n:ℝ)^(s+k+1))⁻¹) := by gcongr
    _ = (2/(n:ℝ))*((n:ℝ)^s)⁻¹ := by rw [pow_succ,pow_add];field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr h₂)

theorem competition (f : ℕ) (hf : 0 < f) {η : ℝ} (hη : 0 < η) :
    quota (2*f) f = 1 ∧ divisor f ≤ 2*f ∧
    (divisor f:ℝ)/(quota ⌊(2+η)*(f:ℝ)⌋₊ f:ℝ) ≤ 2/η := by
  have hd : divisor f ≤ 2*f := by unfold divisor;omega
  refine ⟨by unfold quota;omega,hd,?_⟩
  let q := ⌊(2+η)*(f:ℝ)⌋₊
  have hq : 2*f ≤ q := two_budgets hη
  have he : (quota q f:ℝ) = (q:ℝ)+1-2*f := by
    unfold quota;rw [Nat.cast_sub (by omega)];push_cast;rfl
  have h : (2+η)*(f:ℝ) < q+1 := Nat.lt_floor_add_one _
  have hpos : 0 < (quota q f:ℝ) := by exact_mod_cast (show 0 < quota q f by unfold quota;omega)
  have hd' : (divisor f:ℝ) ≤ 2*f := by exact_mod_cast hd
  apply (div_le_div_iff₀ hpos hη).mpr
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hd' hη.le]

end LightEFTSpanners.NativeWeighted.Layers.Sampler
