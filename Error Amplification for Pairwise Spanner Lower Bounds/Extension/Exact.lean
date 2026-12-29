import Extension.Small
import Extension.Scale
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section

def q (sub : Bool) (k : ℕ) := if sub then k else k+1
def K (sub : Bool) (k : ℕ) := if sub then 2*10^k else 7

def bigConst (a b L : ℝ) (k r B : ℕ) :=
  max 1 (((2*overhead k : ℕ) : ℝ)^a) * factor a b L k r B

variable {N X k d C n s B : ℕ} {a b L : ℝ} {sub : Bool}

lemma big (hk : 0 < k) (hs : 0 < s) (hsn : s ≤ n) (hL : 0 < L)
    (space : feasible sub N X) (h : Input a b L n s)
    (h₁ : overhead k*(n*s^(k-1)) ≤ N) (h₂ : N ≤ 2*overhead k*(n*s^(k-1)))
    (h₃ : K sub k*s^(q sub k) ≤ X) (h₄ : X ≤ B*s^(q sub k)) :
    Target sub N X (2*k-1) ((N : ℝ)^a * (X : ℝ)^rate a b k (q sub k))
      (bigConst a b L k (q sub k) B) := by
  have hq : 0 < q sub k := by unfold q; split <;> omega
  have hK : 0 < K sub k := by unfold K; split <;> positivity
  have ha : 0 < overhead k := by unfold overhead; positivity
  have hn := hs.trans_le hsn
  have lo := (Nat.le_mul_of_pos_left _ hK).trans h₃
  have hb : 0 < B := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at h₄
    exact (Nat.pow_pos hs).not_ge (lo.trans h₄)
  obtain ⟨G,S,hS,lower⟩ := h
  obtain ⟨M,hm,_,out⟩ := amplification G (S ×ˢ S) hk
  rw [square,card_product,hS,← sq,Fintype.card_fin] at out
  obtain ⟨W,inst,F,P,hp⟩ := out
  have countP : count sub P ≤ X := by
    cases sub
    · have eq : s^(k+1) = s^2*s^(k-1) := by rw [← pow_add]; congr 1; omega
      change 7*s^(k+1) ≤ X at h₃
      rw [eq] at h₃
      exact hp.pairs'.trans h₃
    · exact hp.endpoints'.trans h₃
  apply pad F (by unfold bigConst factor; positivity) space (hp.vertices'.trans h₁) countP
  intro H hH
  have ha' : n*s^(k-1) ≤ overhead k*(n*s^(k-1)) := Nat.le_mul_of_pos_left _ ha
  have base := real_transfer hn hs hq hb hk hL (lower M hm) le_rfl ha' lo h₄ (hp.hard H hH)
  have bound := rpow_interval (x := ((n*s^(k-1) : ℕ) : ℝ)) (X := N)
    (K := ((2*overhead k : ℕ) : ℝ)) (by positivity) (by positivity)
    (by exact_mod_cast ha'.trans h₁) (by exact_mod_cast h₂) a
  apply (mul_le_mul_of_nonneg_right bound (by positivity :
    (0 : ℝ) ≤ (X : ℝ)^rate a b k (q sub k))).trans
  unfold bigConst
  rw [mul_assoc,mul_assoc _ (factor ..)]
  exact mul_le_mul_of_nonneg_left base (by positivity)

/-- Uniform two-parameter meaning of the premise, including an arbitrary onset d. -/
def Family (a b L : ℝ) (d : ℕ) :=
  ∀ n s : ℕ, d ≤ s → s ≤ n → Input a b L n s

lemma weaken {r : ℕ} {cost L' : ℝ} (h : Target sub N X r cost L) (hL : L ≤ L') :
    Target sub N X r cost L' := by
  obtain ⟨G,P,hp,hard⟩ := h
  exact ⟨G,P,hp,fun H hh => (hard H hh).trans (mul_le_mul_of_nonneg_right hL (by positivity))⟩

theorem all_targets (sub : Bool) (hk : 0 < k) (hc : 0 < C) (hd : 2 ≤ d) (hl : 0 < L)
    (family : Family a b L d) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*d^k ≤ N → feasible sub N X →
      X^k ≤ C*N^(q sub k) →
      Target sub N X (2*k-1) ((N : ℝ)^a * (X : ℝ)^rate a b k (q sub k)) R := by
  let r := q sub k
  let B := width r (overhead k) (K sub k) C
  let D := K sub k*d^r
  let U := bigConst a b L k r B
  let V := smallConst b L (rate a b k r) d D
  have ha : 0 < overhead k := by unfold overhead; positivity
  have hdp : 0 < d := by omega
  refine ⟨max U V,lt_of_lt_of_le ?_ (le_max_left ..),?_⟩
  · unfold U bigConst factor; positivity
  intro N X hn space cap
  by_cases many : D ≤ X
  · obtain ⟨s,n,hds,hsn,h₁,h₂,h₃,h₄⟩ := scale hk ha hc hdp hn many cap
    exact weaken (big hk (hdp.trans_le hds) hsn hl space
      (family n s hds hsn) h₁ h₂ h₃ h₄) (le_max_left U V)
  · have hdn : d ≤ N := by
      have h : d ≤ d^k := by simpa using Nat.pow_le_pow_right hdp hk
      exact h.trans ((Nat.le_mul_of_pos_left _ ha).trans hn)
    exact weaken (few _ _ (hd.trans hdn) hdp hl (family N d le_rfl hdn) space
      (le_of_not_ge many)) (le_max_right U V)

theorem pairwise (hk : 0 < k) (hc : 0 < C) (hd : 2 ≤ d) (hl : 0 < L)
    (family : Family a b L d) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*d^k ≤ N → 1 ≤ X → X ≤ N^2 →
      X^k ≤ C*N^(k+1) →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P (2*k-1) →
          (N : ℝ)^a * (X : ℝ)^rate a b k (k+1) ≤ R*H.edgeFinset.card := by
  obtain ⟨R,hR,h⟩ := all_targets false hk hc hd hl family
  exact ⟨R,hR,fun N X hn hx hx' cap => h N X hn (by simp [feasible,hx,hx']) cap⟩

theorem subset (hk : 0 < k) (hd : 2 ≤ d) (hl : 0 < L)
    (family : Family a b L d) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*d^k ≤ N → 2 ≤ X → X ≤ N →
      ∃ (G : SimpleGraph (Fin N)) (T : Finset (Fin N)), T.card = X ∧
        ∀ H, Spans G H (T ×ˢ T) (2*k-1) →
          (N : ℝ)^a * (X : ℝ)^rate a b k k ≤ R*H.edgeFinset.card := by
  obtain ⟨R,hR,h⟩ := all_targets true hk (show 0 < 1 by decide) hd hl family
  refine ⟨R,hR,?_⟩
  intro N X hn hx hx'
  obtain ⟨G,P,hp,hard⟩ := h N X hn (by simp [feasible,hx,hx'])
    (by simpa [q] using Nat.pow_le_pow_left hx' k)
  simp only [shape,ite_true] at hp
  obtain ⟨T,ht,rfl⟩ := hp
  exact ⟨G,T,ht,hard⟩
end
end Extension
