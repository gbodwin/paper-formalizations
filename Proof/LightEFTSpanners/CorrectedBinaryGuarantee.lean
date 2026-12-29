import LightEFTSpanners.CorrectedBinaryJob

/-! Conditional cost composition. A single rectangular source drives
the measured result. The time bound holds even on rejected tapes. -/
namespace LightEFTSpanners.Raw.Binary
open Fair Hosts StoredForestHosts CorrectedRuntime FiniteProbability LightSpanners
variable {n q : ℕ}

set_option maxHeartbeats 1200000 in
theorem active_verified {xs : List (Row n)} (hv : Valid xs)
    (z : SeedData n) (hz : seedOK xs q z) (es : Forests n (q+1))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph z.1) (family es))
    (hl : ∀ i, (es i).length ≤ xs.length) (hq : q+2 < n)
    (front budget f h k s : ℕ) (eps eta : ℚ) (hcost : front ≤ budget)
    (hbudget : 2*f+h ≤ q+1) (hf : 2≤f) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (L : ℝ) (hL : 2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ≤ L) :
    Verified xs q f k s eps L (budget + overhead xs f k s eps eta)
      (active xs z es front f h k s eps eta) := by
  rw [active_eq]
  let _ := finiteIndex es
  let _ := indexEq es
  obtain ⟨he,_,hk',heps',_⟩ := precision_fits xs f k s eps eta
  have hs := execute_spec hv he z hz es xs.length hl (by omega) f h k s eps (by omega) hk' heps'
  refine ⟨introStretch_le_twice heps.le hk,tape_bound xs z es f s (by omega) (by omega),
    fun x => Nat.add_le_add hcost (hs x).2.2,?_⟩
  obtain ⟨R,hr,hprob⟩ := controller_spec xs hv f h k s eps (by omega) hbudget hf hh hk heps
    z hz es hp
  refine ⟨R,hr,?_⟩
  apply le_trans _ hprob
  unfold Job.failure
  dsimp only
  apply Law.prob_mono
  intro x bad
  obtain ⟨ha,ho,_⟩ := hs x
  rcases bad with bad | bad
  · exact Or.inl (fun hy => bad (ha.trans hy))
  · right
    intro good
    obtain ⟨hy,hsub,hsp,hw,_⟩ := good
    apply bad
    exact ho.symm ▸ (show Outcome xs R f k eps L
      ((controller xs hv z es f h k s eps).value x).rows from ⟨hy,hsub,hsp,hw.trans hL⟩)

theorem saturated_verified {xs : List (Row n)} (hv : Valid xs)
    (hn : n ≤ q+2) (budget f k s : ℕ) (eps eta : ℚ) (hk : 0<k) (heps : 0<eps)
    (L : ℝ) (hL : 1 ≤ L) :
    Verified xs q f k s eps L (budget + overhead xs f k s eps eta)
      (deterministicJob xs f k s eps eta) := by
  obtain ⟨hsp,R,hr,_,hw⟩ := saturated_run xs hv q f hn _ (threshold heps hk).1
  have hg : Outcome xs R f k eps L xs :=
    ⟨hv,List.Sublist.refl _,hsp,hw.trans hL⟩
  refine ⟨introStretch_le_twice heps.le hk,?_,?_,R,hr,?_⟩
  · simp [Job.bits,deterministicJob]
  · intro x
    apply le_trans _ (Nat.le_add_left _ _)
    unfold overhead afterProducers
    apply le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_right
    unfold totalSlots
    dsimp only
    omega
  · simp only [Job.failure,deterministicJob,Law.prob,ne_eq,not_true_eq_false,hg,
      or_self,ite_false,Finset.sum_const_zero]
    positivity

theorem job_verified {P : Front n} {time : List (Row n) → ℕ → ℕ}
    (hP : P.Contract time) (xs : List (Row n)) (hv : Valid xs)
    (q f h k s : ℕ) (eps eta : ℚ)
    (hbudget : 2*f+h ≤ q+1) (hf : 2≤f) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (L : ℝ) (hL : 2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ≤ L) :
    Verified xs q f k s eps L (time xs q + overhead xs f k s eps eta)
      (job P xs q f h k s eps eta) := by
  unfold job
  split
  · rename_i hn
    have he := extremalLightness_nonneg n (threshold heps hk).2
    apply saturated_verified hv hn _ f k s eps eta hk heps L
    exact le_trans (le_trans (by norm_num : (1:ℝ) ≤ 2)
      (le_add_of_nonneg_right (by positivity))) hL
  · rename_i hn
    obtain ⟨hz,hp,hl,hc⟩ := hP xs hv q (by omega)
    exact active_verified hv _ hz _ hp hl (by omega) _ _ f h k s eps eta hc
      hbudget hf hh hk heps L hL

end LightEFTSpanners.Raw.Binary
