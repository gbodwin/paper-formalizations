import FixedStretch.Queries
import Mathlib.Data.Nat.Sqrt

namespace FixedStretch
open VFTSpanners SimpleGraph
attribute [local instance] Classical.propDecidable

/-- The consequence needed from Conjecture 1, in integral form.
HighGirth G (2*k) rules out cycles of length at most 2*k. -/
def GirthFamily (k : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ G : SimpleGraph (Fin n), HighGirth G (2*k) ∧
      n^(k+1) ≤ C*G.edgeFinset.card^k

def copies : Mode → ℕ → ℕ → ℕ
  | .vertex, _, f => (f+1)/2
  | .edge, k, f => if k = 2 then (f+1)/2 else Nat.sqrt f

def scale : Mode → ℕ → ℕ
  | .vertex, _ => 1
  | .edge, k => if k = 2 then 1 else 2

/-- Integral form of the lower bound, clearing the denominator d*k.
The n exponent after taking roots is (k+1)/k and the f exponent is (k-1)/(d*k). -/
def Large (d k f C n m : ℕ) : Prop :=
  f^(k-1) * n^((k+1)*d) ≤ C*m^(k*d)

theorem copies_spec (mode : Mode) (k f : ℕ) (hf : 1 ≤ f) :
    1 ≤ copies mode k f ∧ f ≤ 4 * copies mode k f ^ scale mode k := by
  cases mode with
  | vertex => simp only [copies,scale,pow_one]; omega
  | edge =>
    by_cases h : k = 2
    · simp [copies,scale,h]; omega
    simp only [copies,scale,ite_eq_right h]
    have hlt := Nat.lt_succ_sqrt f
    have hp : 1 ≤ f.sqrt := by
      by_contra! hn
      rw [show f.sqrt = 0 by omega] at hlt
      omega
    exact ⟨hp, by nlinarith⟩

theorem large_blowup {k d f n t m C : ℕ} (hk : 1 ≤ k)
    (hf : f ≤ 4*t^d) (hc : n^(k+1) ≤ C*m^k) :
    Large d k f (4^(k-1)*C^d) (n*t) (m*t^2) := by
  have he : d*(k-1) + (k+1)*d = 2*(k*d) := by
    rw [Nat.mul_comm d, ← Nat.add_mul, show k-1+(k+1) = 2*k by omega, mul_assoc]
  unfold Large
  calc
    _ ≤ (4*t^d)^(k-1) * (n*t)^((k+1)*d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)
    _ = 4^(k-1)*(n^(k+1))^d*t^(d*(k-1)+(k+1)*d) := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,pow_add]
      ring
    _ ≤ 4^(k-1)*(C*m^k)^d*t^(d*(k-1)+(k+1)*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))
    _ = _ := by rw [he,mul_pow,mul_pow,← pow_mul,← pow_mul]; ring

theorem critical_all {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hg : HighGirth G (2*k)) (mode : Mode) (f : ℕ) :
    Critical (blow G (copies mode k f)) mode f (2*k-1) := by
  cases mode with
  | vertex => exact vertex_critical hg (by simp only [copies]; omega)
  | edge =>
    by_cases h : k = 2
    · subst k
      exact edge_three_critical hg (by simp [copies]; omega)
    · exact edge_critical hg (by simpa [copies,h] using Nat.sqrt_le f)

def Conclusions {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (mode : Mode) (k f : ℕ) : Prop :=
  (∀ J : SimpleGraph V, Span mode H J (2*k-1) f → J = H) ∧
  SubgraphBound H mode (2*k-1) f ∧ BinaryBound H mode (2*k-1) f

/-- Joint conclusion of Theorems 2–5. C is uniform in f, and the graph
orders exceed any requested threshold. -/
def FamilyConclusion (mode : Mode) (k : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ f : ℕ, 1 ≤ f → ∀ N : ℕ, ∃ n : ℕ,
    N ≤ n * copies mode k f ∧ ∃ G : SimpleGraph (Fin n),
      let H := blow G (copies mode k f)
      Large (scale mode k) k f C (Fintype.card (Fin n × Fin (copies mode k f)))
        H.edgeFinset.card ∧ Conclusions H mode k f

theorem lower (mode : Mode) (k : ℕ) (hk : 1 ≤ k) (girth : GirthFamily k) :
    FamilyConclusion mode k := by
  obtain ⟨C,hC,h⟩ := girth
  refine ⟨4^(k-1)*C^(scale mode k),by positivity,?_⟩
  intro f hf N
  obtain ⟨n,hn,G,hg,hc⟩ := h N
  obtain ⟨ht,hf'⟩ := copies_spec mode k f hf
  have crit := critical_all hg mode f
  refine ⟨n,hn.trans (Nat.le_mul_of_pos_right n ht),G,?_,
    fun _ => crit.rigid,crit.subgraph_bound,crit.binary_bound⟩
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,edge_count]
  exact large_blowup hk hf' hc

theorem theorems2_4 (k : ℕ) (hk : 1 ≤ k) (girth : GirthFamily k) :
    FamilyConclusion .vertex k := lower .vertex k hk girth

theorem theorems3_5 (k : ℕ) (hk : 1 ≤ k) (girth : GirthFamily k) :
    FamilyConclusion .edge k := lower .edge k hk girth

end FixedStretch
