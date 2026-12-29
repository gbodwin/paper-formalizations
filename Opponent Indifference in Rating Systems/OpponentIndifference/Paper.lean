import OpponentIndifference.Consequences

/-! An independent interface in raw win probabilities and adjustments.
Only the rating system data and its axioms are shared with the proof implementation. -/
noncomputable section
open Set
namespace OpponentIndifference.Paper
variable (R : System)
def gamma (x u y v : ℝ) := R.α x y * R.σ u v - R.α y x * R.σ v u
def trivialCurve := ∀ x y, R.σ x y = 1/2
def close (P x y : ℝ) := R.σ x y ∈ Ioo (1/2-P) (1/2+P)
def independent := ∃ g : ℝ → ℝ → ℝ, ∀ x u y, gamma R x u y y = g x u
def scale := ∃ p : ℝ, 1/2 < p ∧ ∃ r : ℕ → ℝ, StrictMono r ∧
  ∀ n, R.σ (r (n+1)) (r n) ≥ p
def partialOI (P : ℝ) := ∃ g : ℝ → ℝ → ℝ, ∀ x u y, close R P x y →
  close R P u y → gamma R x u y y = g x u
def constantK (P : ℝ) := ∃ c, ∀ x y, close R P x y → R.α x y + R.α y x = c
def separated (P : ℝ) := ∃ β : ℝ → ℝ, Monotone β ∧ ∀ x y, close R P x y →
  R.σ x y = β x - β y + 1/2
def strongP (P : ℝ) := ∃ g : ℝ → ℝ → ℝ → ℝ, ∀ x u y δ, close R P x y →
  close R P u (y+δ) → gamma R x u y (y+δ) = g x u δ
def linearThrough (a s : ℝ) := 0 < a ∧ 0 < s ∧
  ∀ x y, |x-y| ≤ s → R.σ x y = a*x-a*y+1/2
def sonasLike := ∃ a s, linearThrough R a s

variable {R} {P a s : ℝ}

theorem close_iff (R : System) (P x y : ℝ) : close R P x y ↔ R.Close P x y := by
  rw [close,mem_Ioo,System.Close,System.d]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem trivial_iff : trivialCurve R ↔ R.Trivial univ := by
  simp only [trivialCurve,System.Trivial,mem_univ,true_implies,System.tie_iff]

theorem poi_iff : partialOI R P ↔ R.POI P := by
  simp only [partialOI,System.POI,close_iff]
  rfl

theorem strong_iff : strongP R P ↔ R.PS P := by
  simp only [strongP,System.PS,close_iff]
  rfl

theorem k_iff : constantK R P ↔ R.PK P := by
  simp only [constantK,System.PK,close_iff]
  rfl

theorem separated_iff : separated R P ↔ R.PSep P := by
  simp only [separated,System.PSep,System.PBis,close_iff,System.d,sub_eq_iff_eq_add]

theorem linear_iff : linearThrough R a s ↔ R.Sonas a s := by
  simp only [linearThrough,System.Sonas,System.d,sub_eq_iff_eq_add]

theorem theorem1 (R : System) : ¬ (independent R ∧ scale R) := by
  rintro ⟨⟨g,hg⟩,hs⟩
  exact System.theorem4 (R := R) ⟨g,fun x _ u _ y _ => hg x u y⟩ hs

theorem theorem2 (p : P ∈ Ioc (0:ℝ) (1/2)) (nt : ¬ trivialCurve R) :
    partialOI R P ↔ separated R P ∧ constantK R P := by
  rw [poi_iff,separated_iff,k_iff]
  exact System.theorem2 p.1 (mt trivial_iff.mpr nt)

/-- Definition 3 plus an explicit lower bound on the covered probability range. -/
theorem corrected_theorem3 (p : P ∈ Ioc (0:ℝ) (1/2)) :
    strongP R P ↔ trivialCurve R ∨
      ((∃ a s, linearThrough R a s ∧ P ≤ a*s) ∧ constantK R P) := by
  simp only [strong_iff,trivial_iff,k_iff,linear_iff,System.theorem3 p.1,
    System.matched_range p.1]

theorem printed_theorem3_false :
    ¬ (∀ P ∈ Ioc (0:ℝ) (1/2), ∀ R : System,
      strongP R P ↔ sonasLike R ∧ constantK R P) := by
  intro h
  obtain ⟨hs,_,_,hk⟩ := System.flat_counterexample (show (0:ℝ) < 1/2 by norm_num)
  exact hk (k_iff.mp (((h _ ⟨by norm_num,le_rfl⟩ _).mp (strong_iff.mpr hs)).2))

theorem even_nontrivial_converse_false :
    ¬ (∀ P ∈ Ioc (0:ℝ) (1/2), ∀ R : System, ¬ trivialCurve R →
      sonasLike R ∧ constantK R P → strongP R P) := by
  intro h
  obtain ⟨nt,⟨m,r,sr⟩,k,hn,_⟩ := System.short_radius_counterexample
  exact hn (strong_iff.mp (h _ ⟨by norm_num,le_rfl⟩ _ (mt trivial_iff.mp nt)
    ⟨⟨m,r,linear_iff.mpr sr⟩,k_iff.mpr k⟩))

theorem printed_lemma14_false :
    ¬ (∀ (R : System) (a s : ℝ), 0 < a → 0 < s → R.σ s 0 - 1/2 ∈ Ioc (0:ℝ) (1/2) →
        (linearThrough R a s ↔ ∀ x y, close R (R.σ s 0 - 1/2) x y →
          R.σ x y = a*x - a*y + 1/2)) := by
  intro h
  obtain ⟨p,q,b,n⟩ := System.plateau_counterexample
  apply n
  apply linear_iff.mp
  apply (h System.quarter 1 1 one_pos one_pos ⟨p,q⟩).mpr
  intro x y t
  exact sub_eq_iff_eq_add.mp (b x y ((close_iff ..).mp t))

end OpponentIndifference.Paper
