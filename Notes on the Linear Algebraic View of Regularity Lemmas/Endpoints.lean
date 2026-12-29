import Notes.Equal
import Directions

noncomputable section
namespace Endpoints
open Notes Finset
open scoped Classical

/- L261–275. Algorithm 2 queries the current rank. Its stopping test is
weaker than the scheduled one, even when every move embeds into the schedule. -/
section Actual
variable {V W : Type*} [Fintype V] [Fintype W]
variable (A : Mat V W) (e : ℝ) (f : ℕ → ℕ)

def Eligible (B Q : Mat V W) :=
  Q.rank ≤ f B.rank ∧ (frob V W).dot (A-B) Q = (frob V W).dot Q Q ∧
    e * F A < F Q

inductive Actual : ℕ → Mat V W → Prop where
  | start : Actual 0 0
  | step {i B Q} : Actual i B → Eligible A e f B Q → Actual (i+1) (B+Q)

variable {A e f} {i : ℕ} {B : Mat V W}
theorem embed (he : 0 < e) (hf : Monotone f) (r : Actual A e f i B) :
    Paths.Run (frob V W) (linear V W) A e f i B := by
  induction r with
  | start => exact .start
  | @step i B Q _ h ih =>
    have hb : B.rank ≤ steps f i := (Paths.invariant he ih).1
    exact .step ih ⟨h.1.trans (hf hb),h.2⟩

theorem actual_length (he : 0 < e) (hf : Monotone f) (r : Actual A e f i B) :
    (i:ℝ) < 1/e^2 := Paths.length he (embed he hf r)

theorem actual_stop (he : 0 < e) (hf : Monotone f) (r : Actual A e f i B)
    (stop : ¬ ∃ Q, Eligible A e f B Q) :
    (i:ℝ) < 1/e^2 ∧ B.rank ≤ steps f (rounds e) ∧
    topRank (f B.rank) (A-B) ≤ e * F A := by
  have hr := embed he hf r
  have hi := Paths.length he hr
  have hb : B.rank ≤ steps f i := (Paths.invariant he hr).1
  refine ⟨hi,hb.trans (steps_mono f (Nat.le_floor hi.le)),?_⟩
  apply csSup_le ⟨_,Geometry.zero_mem _ _ _ _⟩
  rintro _ ⟨Q,hQ,hq,rfl⟩
  exact le_of_not_gt fun h => stop ⟨Q,hQ,hq,h⟩

end Actual

/- L880–889. The intermediate inequality at exponent zero would say 2 ≤ 1.
The composite inequality is valid for every natural exponent. -/
theorem first_step : ¬ 2 * (16:ℕ)^0 ≤ 32^0 := by decide

theorem growth32 (j : ℕ) : j + 16^j ≤ 32^j := by
  cases j with
  | zero => decide
  | succ j =>
    have hj : j + 1 ≤ 16^(j+1) := by
      exact (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
    calc
      _ ≤ 2 * 16^(j+1) := by omega
      _ ≤ 2^(j+1) * 16^(j+1) :=
        Nat.mul_le_mul_right _ (show 2 ≤ 2^(j+1) from (pow_one 2).symm.le.trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = _ := by rw [← mul_pow]; rfl

/- L1016–1025. Any multiplier covered by a dyadic precision parameter
adds at most that parameter to the height 4i. -/
theorem height {m h : ℕ} (hm : m ≤ 2^h) (i : ℕ) :
    m * 4^(steps (demand m) i) ≤ tower (h + 4*i) := by
  apply tower_steps _ i
  cases h with
  | zero => simpa [tower] using hm
  | succ h =>
    rw [tower]
    exact hm.trans (Nat.pow_le_pow_right (by decide) (tower_start h))

theorem rounded {e : ℝ} (he : 0 < e) (i : ℕ) :
    let m := ⌈1/e⌉₊
    (∀ j : ℕ, (1/e)^2 * 16^j ≤ (demand m j : ℝ)) ∧
    m * 4^(steps (demand m) i) ≤ tower (Nat.clog 2 m + 4*i) := by
  intro m
  refine ⟨fun j => ?_,height (Nat.le_pow_clog (by decide) m) i⟩
  rw [demand]
  push_cast
  rw [mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul]
  change _ ≤ (m:ℝ)^2 * ((4:ℝ)^2)^j
  rw [show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.le_ceil (1/e)) 2) (by positivity)

/- L1117–1236. No assumption about the number of irregular pairs,
and the block size is the actual width after removing the exceptions. -/
variable {V : Type*}
theorem strict_mass (A : Mat V V) (Q : Parts V) {e n : ℝ} {d : ℕ}
    (he : 0 < e) (hu : Uniform Q d) (hd : 0 < d)
    (hn : 0 ≤ n) (hh : n ≤ 2 * ((Q.card:ℝ)*d))
    (ht : total A Q < e^2/4 * n^2) :
    ((irregular A Q e).card:ℝ) < e * (Q.card:ℝ)^2 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (d:ℝ)^2 by positivity)
  apply lt_of_mul_lt_mul_left _ he.le
  rw [← mul_assoc e _ ((d:ℝ)^2)]
  calc
    _ ≤ total A Q := uniform_mass _ _ hu _
    _ < e^2/4 * n^2 := ht
    _ ≤ e^2/4 * (2 * ((Q.card:ℝ)*d))^2 := by gcongr
    _ = _ := by ring

variable [Fintype V]
theorem strict11 (G : SimpleGraph V) [Nonempty V] {e : ℝ} (he : 0 < e) :
    ∃ (Q : Parts V) (d : ℕ), Proper Q ∧ Uniform Q d ∧ 0 < d ∧ 0 < Q.card ∧
      Q.card ≤ tower (5 * equalRounds e + 1) ∧
      ((leftover Q).card : ℝ) < e * Fintype.card V ∧
      ((irregular (adj G) Q e).card : ℝ) < e * (Q.card : ℝ)^2 := by
  let r := equalRounds e
  let m := r + 2
  have hm : 0 < m := by omega
  have he' : 0 < e^2 / 4 := by positivity
  obtain ⟨k,hk,B,hB,h⟩ := theorem6 (adj G) he' (demand m)
  obtain ⟨P,hp,hc,c,hb⟩ := refine_cut hB
  obtain ⟨Q,d,hq,hu,hd,hr,hn,hl⟩ := equitable hp hc (by positivity) hm
  have hcount := count_uniform Q hq.1 hu
  have hN := Fintype.card_pos (α := V)
  have hhalf : Fintype.card V ≤ 2 * (Q.card*d) := by
    have h2 := Nat.mul_le_mul_left (leftover Q).card (show 2 ≤ m by omega)
    omega
  have hqpos : 0 < Q.card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at hhalf
    omega
  refine ⟨Q,d,hq,hu,hd,hqpos,?_,?_,?_⟩
  · have hs : m ≤ tower (r+1) := tower_start (r+1)
    have hs' := tower_steps hs r
    rw [show 5 * equalRounds e + 1 = r + 1 + 4*r by unfold r; omega]
    exact hn.trans ((Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) hk)).trans hs')
  · apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ m by positivity)
    calc
      _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hl
      _ < _ := by
        have ht := mul_lt_mul_of_pos_right (multiplier he) (show (0:ℝ) < Fintype.card V by positivity)
        change 1 * _ < e * (m:ℝ) * _ at ht
        linarith
  · obtain ⟨b,hb'⟩ := flat_refinement hb hr
    have ht := discrepancy_bound G hq.1 hb' he' (Nat.pow_le_pow_left hn 2) h
    have hs : (Fintype.card V : ℝ) ≤ 2 * ((Q.card:ℝ)*d) := by exact_mod_cast hhalf
    exact strict_mass _ _ he hu hd (by positivity) hs ht
end Endpoints
