import RoundFive
namespace MLWAS.Correction
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {S : Finset V} {T : ℕ → Finset V} {L : ℕ}

def Live (G : Graph V) (S : Finset V) :=
  ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ ∃ d, Walk G G.E x y d

theorem live_connected (h : Antitone T) (c : ConnectedOn G (T 0))
    (i : ℕ) (hi : i < height T L) : Live G (T i) := by
  intro x hx
  obtain ⟨y,hy,n⟩ := exists_mem_ne ((kept h).mp hi).2 x
  exact ⟨y,hy,n,c x (h (Nat.zero_le _) hx) y (h (Nat.zero_le _) hy)⟩

theorem price {A : ℝ} {H : Edges V} (p : 0 ≤ A) (live : Live G S)
    (bound : Spans G H (2*G.W) S ∧ (H.card:ℝ) ≤ A * Real.sqrt S.card) :
    AtLevel G S H (2*A) := by
  refine ⟨bound.1,fun K ok => ?_⟩
  have l : S.card ≤ 2*K.card := by
    apply incident
    intro x hx
    obtain ⟨y,hy,n,d,w⟩ := live x hx
    obtain ⟨k,path,_⟩ := ok.2 x hx y hy d w
    cases path with
    | nil => contradiction
    | cons e _ => exact ⟨_,e⟩
  calc
    _ ≤ A*Real.sqrt S.card*Real.sqrt S.card :=
      mul_le_mul_of_nonneg_right bound.2 (Real.sqrt_nonneg _)
    _ = A*S.card := by rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)]
    _ ≤ A*(2*K.card) := mul_le_mul_of_nonneg_left (by exact_mod_cast l) p
    _ = _ := by ring

variable [Fintype V]

/-- Printed threshold, printed purchase test. No extra guard. -/
def literal (G : Graph V) (S : Finset V) :=
  if h : 0 < printed G S then construct G S h else ∅

def base (G : Graph V) : ℝ := 24 * Fintype.card V * G.W
def paper (G : Graph V) : ℝ := base G * Real.sqrt G.W

theorem literal_size (G : Graph V) (S : Finset V) (hw : 1 ≤ G.W) (hs : 1 < S.card) :
    Spans G (literal G S) (2*G.W) S ∧
    ((literal G S).card:ℝ) ≤ paper G * Real.sqrt S.card := by
  let t := printed G S
  let r := Real.sqrt ((S.card:ℝ)*G.W)
  have w : (1:ℝ) ≤ G.W := by exact_mod_cast hw
  have s : (1:ℝ) ≤ S.card := by exact_mod_cast hs.le
  have a : 1 ≤ r := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le s w)
  have b : r ≤ t := Nat.le_ceil r
  have hi : (t:ℝ) ≤ 2*r := (Nat.ceil_lt_add_one (zero_le_one.trans a)).le.trans (by linarith)
  have pos : (0:ℝ) < t := zero_lt_one.trans_le (a.trans b)
  have ht : 0 < t := by exact_mod_cast pos
  rw [literal,dite_eq_left ht]
  obtain ⟨ok,q⟩ := construct_spec G S ht
  refine ⟨ok,?_⟩
  have u : (S.card:ℝ)*(2*G.W+1)*(2*G.W+1) ≤ 9*G.W*(t:ℝ)^2 := by
    calc
      _ ≤ (S.card:ℝ)*(3*G.W)*(3*G.W) := by gcongr <;> linarith
      _ = 9*G.W*r^2 := by unfold r; rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by gcongr
  have v : (t:ℝ)*t + (t+1)*t ≤ 3*G.W*t*t := by
    have z : 1 ≤ (t:ℝ) := a.trans b
    nlinarith [mul_le_mul_of_nonneg_right w (sq_nonneg (t:ℝ))]
  have cc : ((construct G S ht).card:ℝ)*t ≤
      Fintype.card V*((t:ℝ)*t+(t+1)*t+S.card*(2*(G.W:ℝ)+1)*(2*G.W+1)) := by
    exact_mod_cast q
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ Fintype.card V * (12*(G.W:ℝ)*t*t) := by
      apply cc.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [u,v]
    _ = 12*(Fintype.card V:ℝ)*G.W*t*t := by ring
    _ ≤ 12*(Fintype.card V:ℝ)*G.W*(2*r)*t := by gcongr
    _ = _ := by unfold paper base r; rw [Real.sqrt_mul (by positivity)]; ring

theorem printed_five (h : Antitone T) (w : 1 ≤ G.W)
    (live : ∀ i < height T L, Live G (T i)) :
    Correct G h L (literal G ∘ T) (2*paper G) := by
  apply round_five h (by unfold paper base; positivity)
  exact fun i hi => price (by unfold paper base; positivity) (live i hi)
    (literal_size G _ w ((kept h).mp hi).2)

theorem balanced_five (h : Antitone T)
    (live : ∀ i < height T L, Live G (T i)) :
    Correct G h L (solve G ∘ T) (2*base G) := by
  apply round_five h (by unfold base; positivity)
  exact fun i hi => price (by unfold base; positivity) (live i hi) (subsetwise G _)

theorem connected_five (h : Antitone T) (c : ConnectedOn G (T 0)) (w : 1 ≤ G.W) (L : ℕ) :
    Correct G h L (literal G ∘ T) (2*paper G) ∧
    Correct G h L (solve G ∘ T) (2*base G) :=
  ⟨printed_five h w (live_connected h c),balanced_five h (live_connected h c)⟩
end
end MLWAS.Correction
