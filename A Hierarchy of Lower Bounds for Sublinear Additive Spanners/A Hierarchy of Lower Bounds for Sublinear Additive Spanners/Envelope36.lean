import Review36
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace Review36
variable {k r d i : ℕ} {a b : ℕ → ℝ}

def running (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => u 0
  | i+1 => max (running u i) (u (i+1))

theorem running_mono (u : ℕ → ℕ) : Monotone (running u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [running]
  exact le_max_left ..

theorem below (u : ℕ → ℕ) (n : ℕ) : u n ≤ running u n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [running]; exact le_max_right ..

theorem attained (u : ℕ → ℕ) (n : ℕ) : ∃ t ≤ n, running u n = u t := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    rw [running]
    rcases max_choice (running u n) (u (n+1)) with e|e
    · obtain ⟨t,h,l⟩ := ih
      exact ⟨t,by omega,e.trans l⟩
    · exact ⟨n+1,le_rfl,e⟩

def power (k d : ℕ) := (d:ℝ)^(1-1/(k:ℝ))
def scale (k r d : ℕ) := if d ≤ r^k then power k d else (d:ℝ)/r

def direct (k r : ℕ) (a b : ℕ → ℝ) (d : ℕ) : ℕ :=
  ⌊(d:ℝ) + (if d ≤ r^k then a d else b d) * scale k r d⌋₊

def stretch (k r : ℕ) (a b : ℕ → ℝ) : ℕ → ℕ := running (direct k r a b)

theorem monotone_stretch (k r : ℕ) (a b : ℕ → ℝ) :
    Monotone (stretch k r a b) := running_mono _

theorem integer_cover {V : Type} {G S : SimpleGraph V} (h : Covers G S k r a b) :
    S ≤ G ∧ ∀ x y, G.Reachable x y →
      S.Reachable x y ∧ S.dist x y ≤ stretch k r a b (G.dist x y) := by
  refine ⟨h.1,?_⟩
  intro x y q
  obtain ⟨u,_,l,g⟩ := h.2 x y q
  refine ⟨u,le_trans ?_ (below (direct k r a b) _)⟩
  apply Nat.le_floor
  by_cases s : G.dist x y ≤ r^k
  · simpa only [scale,power,ite_eq_left s] using l s
  · simpa only [scale,ite_eq_right s] using g (lt_of_not_ge s)

theorem scale_mono (hk : 2 ≤ k) (hr : 4 ≤ r) (hi : i ≤ d) :
    scale k r i ≤ scale k r d := by
  have hp : 0 ≤ 1-1/(k:ℝ) := by
    have z : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num) z).trans (by norm_num))
  have grow : power k i ≤ power k d :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hi) hp
  unfold scale
  by_cases s : d ≤ r^k
  · rw [ite_eq_left s,ite_eq_left (hi.trans s)]
    exact grow
  rw [ite_eq_right s]
  split
  · apply grow.trans
    have g := lt_of_not_ge s
    have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have lower : 4^k ≤ d := (Nat.pow_le_pow_left hr k).trans g.le
    have h : (r:ℝ) ≤ Hierarchy.Upper.Peel.root k d := by
      apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega)
        (by unfold Hierarchy.Upper.Peel.root; positivity)
      rw [(Hierarchy.Upper.Peel.bounds hk lower).2]
      exact_mod_cast g.le
    rw [power,Real.rpow_sub dp,Real.rpow_one,one_div]
    exact div_le_div_of_nonneg_left dp.le (by positivity) h
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)

def finiteMajorant (k : ℕ) (a b : ℕ → ℝ) (i : ℕ) :=
  ⌊(i:ℝ) + (|a i| + |b i|)*(power k i + i)⌋₊

theorem bounded_early (hr : 4 ≤ r) (k i : ℕ) (a b : ℕ → ℝ) :
    direct k r a b i ≤ finiteMajorant k a b i := by
  have pos : 0 ≤ power k i := by unfold power; positivity
  have hu : 0 ≤ scale k r i := by unfold scale; split <;> positivity
  have h : (if i ≤ r^k then a i else b i) ≤ |a i| + |b i| := by
    split
    · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have s : scale k r i ≤ power k i + i := by
    unfold scale
    split
    · exact le_add_of_nonneg_right (by positivity)
    · have h1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      exact (div_le_self (by positivity) h1).trans (le_add_of_nonneg_left pos)
  apply Nat.floor_mono
  exact add_le_add_right (mul_le_mul h s hu (by positivity)) _

/-- With common coefficients, N is independent of the radius. This
    also specializes to a fixed radius with its own long coefficient. -/
theorem eventual_envelope (hk : 2 ≤ k)
    (ha : Tendsto a atTop (𝓝 (4*(k:ℝ)))) (hb : Tendsto b atTop (𝓝 (4*(k:ℝ)))) :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ r : ℕ, 4 ≤ r → ∀ d ≥ N,
      (stretch k r a b d:ℝ) ≤ d + (4*(k:ℝ)+η)*scale k r d := by
  intro η hη
  have hi : 4*(k:ℝ) < 4*k+η := by linarith
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((ha.eventually (gt_mem_nhds hi)).and (hb.eventually (gt_mem_nhds hi)))
  let N := running (finiteMajorant k a b) n
  refine ⟨N,?_⟩
  intro r hr d hd
  have hp : 0 ≤ scale k r d := by unfold scale power; split <;> positivity
  obtain ⟨t,ht,eq⟩ := attained (direct k r a b) d
  unfold stretch
  rw [eq]
  rcases le_total t n with small|large
  · have le : direct k r a b t ≤ N :=
      (bounded_early hr _ _ _ _).trans
        ((below _ t).trans (running_mono _ small))
    exact (Nat.cast_le.mpr (le.trans hd)).trans (le_add_of_nonneg_right (by positivity))
  have h : (if t ≤ r^k then a t else b t) ≤ 4*(k:ℝ)+η := by
    have h1 : a t < 4*(k:ℝ)+η := (hn t large).1
    have h2 : b t < 4*(k:ℝ)+η := (hn t large).2
    split
    · exact h1.le
    · exact h2.le
  have p : 0 ≤ scale k r t := by unfold scale power; split <;> positivity
  have u : direct k r a b t ≤ ⌊(d:ℝ)+(4*(k:ℝ)+η)*scale k r d⌋₊ :=
    Nat.floor_mono (add_le_add (Nat.cast_le.mpr ht)
      (mul_le_mul h (scale_mono hk hr ht) p (by positivity)))
  exact (Nat.cast_le.mpr u).trans (Nat.floor_le (by positivity))


/-- Both coefficients can be picked before the radius for the resized family. -/
theorem ordered_uniform (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ → ℝ,
      (∀ r : ℕ, 4 ≤ r → Family k r (2*r+6) 6 a a ∧ Monotone (stretch k r a a)) ∧
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ r : ℕ, 4 ≤ r → ∀ d ≥ N,
        (stretch k r a a d:ℝ) ≤ d + (4*(k:ℝ)+η)*scale k r d := by
  obtain ⟨_,a,g,f⟩ := uniform k hk
  exact ⟨a,fun r hr => ⟨f r hr,monotone_stretch ..⟩,eventual_envelope hk g g⟩

/-- At unchanged construction radius the threshold may depend on r. -/
theorem ordered_fixed (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ → ℝ, ∀ r : ℕ, 4 ≤ r → ∃ b : ℕ → ℝ,
      Family k r r 2 a b ∧ Monotone (stretch k r a b) ∧
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ d ≥ N,
        (stretch k r a b d:ℝ) ≤ d + (4*(k:ℝ)+η)*scale k r d := by
  obtain ⟨_,a,g,f⟩ := fixed k hk
  refine ⟨a,?_⟩
  intro r hr
  obtain ⟨b,u,v⟩ := f r hr
  refine ⟨b,v,monotone_stretch ..,?_⟩
  intro η hη
  obtain ⟨N,p⟩ := eventual_envelope hk g u η hη
  exact ⟨N,p r hr⟩

end Review36
end
