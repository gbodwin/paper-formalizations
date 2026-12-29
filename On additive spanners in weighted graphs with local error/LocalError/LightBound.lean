import Mathlib.Tactic.FieldSimp
import LocalError.LightCompletion
import LocalError.Relax

noncomputable section
namespace LocalError.Network
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {N : Network V}
    {T : Finset (Sym2 V)} {ε β : ℝ}

def radius (ε : ℝ) : ℝ := min 1 (ε/4)
def depth (ε : ℝ) : ℕ := ⌈4/radius ε⌉₊
def factor (ε : ℝ) : ℝ := 2 + 27*((depth ε : ℝ)+1)/radius ε

theorem radius_pos (he : 0 < ε) : 0 < radius ε := lt_min one_pos (by positivity)
theorem factor_pos (he : 0 < ε) : 0 < factor ε := by
  have h := radius_pos he
  unfold factor
  positivity

private theorem arithmetic {M S a g d w I X L : ℝ} (hm : 0 ≤ M) (hs : 1 ≤ S)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d) (hl : 0 ≤ L)
    (hI : I ≤ (1+S)*M) (hsz : M ≤ d*g*S)
    (hx : 0 ≤ X) (hub : X ≤ 3*M)
    (h : a*(d*g)*w ≤ a*(d*g)*I + 3*X^2*L) :
    w ≤ (2 + 27*L/a)*S*M := by
  have h1 : I ≤ 2*S*M := hI.trans (mul_le_mul_of_nonneg_right (by linarith) hm)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a*(d*g) by positivity)
  have h3 := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hx (by positivity : 0 ≤ 3*M)).mpr hub) hl
  have h4 := mul_le_mul_of_nonneg_right hsz (show 0 ≤ M*L by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < a*(d*g) by positivity)
  calc
    _ ≤ a*(d*g)*(2*S*M) + 27*(d*g*S)*(M*L) := by linarith
    _ = _ := by field_simp

theorem lightBound (ht : N.Connected T) (hv : N.Valid T) (he : 0 < ε)
    (hb : 0 ≤ β) (hb' : β ≤ 1)
    (d S : ℕ) (hd : 0 < d) (hs : 1 ≤ S) (hn : Fintype.card V ≤ d*S)
    (seed : ∀ g : ℝ, 0 ≤ g → Fintype.card V*g = N.weight T →
      ∃ I, N.Valid I ∧ T ⊆ I ∧ N.weight I ≤ (1+(S:ℝ))*N.weight T ∧
        N.Rich I (N.mass T g) (N.weight T) (d*g) β) :
    ∃ K, N.Spans univ K (4*β+ε) ∧ N.weight K ≤ factor ε * S * N.weight T := by
  have hM := N.weight_nn T
  by_cases hz : N.weight T = 0
  · refine ⟨T,⟨hv,?_⟩,by rw [hz,mul_zero]⟩
    intro z _ p _
    obtain ⟨q,hq⟩ := ht z.1 z.2
    apply (bypass_route q hq).weaken
    rw [hz]
    have hw := (peak_bound p).1
    have hc := cost_nonneg p
    positivity
  have hp : 0 < N.weight T := lt_of_le_of_ne hM (Ne.symm hz)
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let g := N.weight T / (Fintype.card V : ℝ)
  have hg : 0 < g := div_pos hp hn'
  have eq : (Fintype.card V:ℝ)*g = N.weight T := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨I,hi,inc,hI,hr⟩ := seed g hg.le eq
  have ha := radius_pos he
  have ha' : radius ε ≤ 1 := min_le_left _ _
  have hL : (8:ℝ) ≤ depth ε * (2*radius ε) := by
    have h : (4:ℝ) ≤ depth ε * radius ε := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    linarith
  obtain ⟨K,hK,hcost⟩ := lightComplete ht inc hi hr hg.le (by positivity) hb hb' ha.le ha' hL univ
  refine ⟨K,hK.relax (by linarith [show radius ε ≤ ε/4 from min_le_right _ _]),?_⟩
  have hub := N.mass_total T g
  rw [eq] at hub
  apply arithmetic (X := ∑ x, N.mass T g x) (I := N.weight I) (d := (d:ℝ)) (g := g)
    hM (by exact_mod_cast hs) ha hg (by positivity) (by positivity) hI
  · calc
      _ = (Fintype.card V:ℝ)*g := eq.symm
      _ ≤ ((d:ℝ)*S)*g := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hg.le
      _ = _ := by ring
  · exact sum_nonneg (fun x _ => hg.le.trans (N.mass_ge T g x))
  · linarith
  · exact hcost

end LocalError.Network
