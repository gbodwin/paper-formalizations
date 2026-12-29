import VFTSpanners.FiniteBound

namespace VFTSpanners

/-- The exact paper sample size for positive n and f. -/
def paperSample (n f : ℕ) := (n-1)/(2*f)+1

theorem paperSample_bounds (n f : ℕ) (hf : 1 ≤ f) (hn : 4*f < n) :
    3 ≤ paperSample n f ∧ paperSample n f ≤ n ∧
    (paperSample n f-1)*(2*f) < n ∧ n ≤ paperSample n f*(2*f) := by
  have hp : 0 < 2*f := by omega
  have ha : 2 ≤ (n-1)/(2*f) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hb := Nat.div_le_self (n-1) (2*f)
  have hc := Nat.div_mul_le_self (n-1) (2*f)
  have hd := Nat.lt_mul_div_succ (n-1) hp
  rw [Nat.mul_comm (2*f)] at hd
  unfold paperSample
  simp only [Nat.add_sub_cancel]
  omega

/-- Division-free finite estimate. The pair of endpoints survives at rate
at least 1/(6f²), and the conditional rate for the third vertex is at most
1/(2f). The existing fixed-size sample count supplies the expectation. -/
theorem ceiling_arithmetic (n r m b f q : ℕ) (hf : 1 ≤ f)
    (hr : 3 ≤ r) (hrn : r ≤ n) (hlo : (r-1)*(2*f) < n) (hhi : n ≤ r*(2*f))
    (hb : b ≤ f*m)
    (hcount : m * Nat.choose (n-2) (r-2) ≤
      Nat.choose n r * q + b * Nat.choose (n-3) (r-3)) :
    m ≤ 12*f^2*q := by
  let A := Nat.choose (n-2) (r-2)
  let C := Nat.choose n r
  let D := Nat.choose (n-3) (r-3)
  have hratio : (n-2)*D = A*(r-2) := choose_three_two n r (by omega) hr
  have hcond : 2*f*D ≤ A := by
    have h2 : (r-2)*(2*f) ≤ n-2 := by
      rw [show r-1 = (r-2)+1 by omega,Nat.add_mul,one_mul] at hlo
      omega
    apply Nat.le_of_mul_le_mul_left (c := n-2) _ (by omega)
    calc
      _ = ((n-2)*D)*(2*f) := by ring
      _ = A*((r-2)*(2*f)) := by rw [hratio,mul_assoc]
      _ ≤ A*(n-2) := Nat.mul_le_mul_left A h2
      _ = _ := mul_comm _ _
  have hbudget : 2*(b*D) ≤ m*A := calc
    _ ≤ 2*(f*m*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = m*(2*f*D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcond
  have hc : m*A ≤ C*q+b*D := hcount
  have hhalf : m*A ≤ 2*(C*q) := by omega
  have hr1 : n-1 ≤ (r-1)*(3*f) := by
    have h3 := Nat.mul_le_mul_right f hr
    rw [show r = r-1+1 by omega,add_mul,one_mul] at hhi h3
    nlinarith only [h3,hhi,show n-1 ≤ n from Nat.sub_le _ _]
  have hprob : n*(n-1)*A = C*r*(r-1) := choose_two_ratio n r (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left (c := C*r*(r-1)) _
    (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hrn) (by omega)) (by omega))
  calc
    _ = n*(n-1)*(m*A) := by rw [← hprob]; ring
    _ ≤ (r*(2*f)*((r-1)*(3*f)))*(2*(C*q)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hhi hr1) hhalf
    _ = _ := by ring

attribute [local instance] Classical.propDecidable

/-- Lemma 4 at the printed ceiling, with a finite uniform constant for n>4f. -/
theorem lemma_four_ceiling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset (V × Sym2 V)) (k f : ℕ) (hf : 1 ≤ f)
    (hn : 4*f < Fintype.card V) (hB : IsBlockingSet G (k+1) B)
    (hb : B.card ≤ f*G.edgeFinset.card) :
    ∃ S : Finset V, S.card = paperSample (Fintype.card V) f ∧
      G.edgeFinset.card ≤ 12*f^2 * (prunedGraph G S B).edgeFinset.card ∧
      ∀ a : (S : Set V), ∀ p : (prunedGraph G S B).Walk a a, p.IsCycle → k+1 < p.length := by
  obtain ⟨hr,hrn,hlo,hhi⟩ := paperSample_bounds _ _ hf hn
  obtain ⟨S,hS,hc,hg⟩ := exists_dense_high_girth_sample G B (k+1) _ hr hrn hB
  exact ⟨S,hS,ceiling_arithmetic _ _ _ _ _ _ hf hr hrn hlo hhi hb hc,hg⟩

end VFTSpanners
