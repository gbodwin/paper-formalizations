import FixedStretch.Compression
import FixedStretch.RealRates
import FixedStretch.Incidence

namespace FixedStretch.Grouping
open SimpleGraph VFTSpanners Filter
attribute [local instance] Classical.propDecidable

def width (n : ℕ) := Nat.log 2 n + 1

theorem width_spec (n : ℕ) : n+1 ≤ 2^width n := Nat.lt_pow_succ_log_self (by decide) n

/-- Any fixed multiple of any fixed power of the label width is eventually
strictly below the number of labels. -/
theorem tiny (A k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ (A * width n)^k < n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)
  let C := ((2*A)^k : ℕ) + 1
  have hc : (0:ℝ) < C := by dsimp [C]; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (lim.eventually_lt_const (show 0 < 1/(C : ℝ) by positivity))
  refine ⟨2^(M+1),?_⟩
  intro n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  let b := Nat.log 2 n
  have hb : M+1 ≤ b := Nat.le_log_of_pow_le (by decide) hn
  have h := hM b (by omega)
  rw [div_lt_div_iff₀ (by positivity) hc,one_mul] at h
  have he : b^k*C < 2^b := by exact_mod_cast h
  refine ⟨hp,lt_of_lt_of_le (lt_of_le_of_lt ?_ he) (Nat.pow_log_le_self 2 hp.ne')⟩
  calc
    _ ≤ (A*(2*b))^k := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left A (by change b+1 ≤ 2*b; omega)) _
    _ = b^k*(2*A)^k := by rw [← mul_pow]; ring
    _ ≤ b^k*C := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem choose_groups (R : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, 0 < t ∧ ∃ q : ℕ, t ≤ q*q ∧ q ≤ t ∧
      8*72*R*q*width t ≤ t := by
  obtain ⟨T,hT⟩ := tiny (16*72*R) 2
  refine ⟨max T 4,?_⟩
  intro t ht
  obtain ⟨hp,h⟩ := hT t (by omega)
  have ht' : 4 ≤ t := by omega
  have h₁ := Nat.sqrt_le t
  have h₂ := Nat.lt_succ_sqrt t
  have hs : 16*72*R*width t ≤ t.sqrt := Nat.le_sqrt.mpr (by simpa [sq] using h.le)
  have h₃ : 2 ≤ t.sqrt := Nat.le_sqrt.mpr ht'
  refine ⟨hp,t.sqrt + 1,by nlinarith,by nlinarith,?_⟩
  calc
    _ ≤ 8*72*R*(2*t.sqrt)*width t := by gcongr; omega
    _ = (16*72*R*width t)*t.sqrt := by ring
    _ ≤ t.sqrt*t.sqrt := Nat.mul_le_mul_right _ hs
    _ ≤ t := h₁

theorem base_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hg : HighGirth G (2*k)) :
    G.edgeFinset.card ^ k ≤ 72^k * Fintype.card V ^ (k+1) := by
  have h : IsBlockingSet G (2*k-1+1) (↑(∅ : Finset (V × Sym2 V))) := by
    refine ⟨by simp,?_⟩
    intro a p hp hl
    have := hg a p hp
    omega
  simpa using blocking_size G k 1 hk le_rfl ∅ h (by simp)

theorem rate_arithmetic (n m t q f k R : ℕ)
    (hn : (4*R*(1+2*f)*width n)^k < n)
    (hm : m^k ≤ 72^k*n^(k+1)) (ht : 1 ≤ t) (htn : t ≤ n)
    (hq : 8*72*R*q*width t ≤ t) :
    (R*cost n m t q f (width t) (2*width n))^k ≤
      n^(k+1) * (t^2)^k := by
  let X := n*t*width t + n*t*t*(2*f)*(2*width n)
  let Y := 2*m*t*(q*width t+q*width t)
  have hx : (2*R*X)^k ≤ n^(k+1) * (t^2)^k := by
    have hw : width t ≤ width n := Nat.succ_le_succ (Nat.log_mono_right htn)
    have he : n*t*width t ≤ n*t*t*(2*width n) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ ht) (by omega)
    calc
      _ ≤ (n*(4*R*(1+2*f)*width n)*t^2)^k := by
        apply Nat.pow_le_pow_left
        unfold X
        apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right he _))
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [mul_pow,mul_pow,pow_succ n k]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn.le)
  have hy : (2*R*Y)^k ≤ n^(k+1) * (t^2)^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 72^k by positivity)
    calc
      _ = (m*t*(8*72*R*q*width t))^k := by rw [← mul_pow]; unfold Y; ring
      _ ≤ (m*t*t)^k := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hq) _
      _ ≤ _ := by
        rw [mul_assoc m,← sq,mul_pow,← mul_assoc]
        exact Nat.mul_le_mul_right _ hm
  change (R*(X+Y))^k ≤ _
  rcases le_total X Y with h|h
  · exact (Nat.pow_le_pow_left (by nlinarith : R*(X+Y) ≤ 2*R*Y) _).trans hy
  · exact (Nat.pow_le_pow_left (by nlinarith : R*(X+Y) ≤ 2*R*X) _).trans hx

/-- No density lower bound or girth conjecture is needed. The order
threshold may depend on the fault budget and copy count. -/
theorem host_rate (k R : ℕ) (hk : 2 ≤ k) :
    ∃ T : ℕ, ∀ t ≥ T, 0 < t ∧ ∀ f : ℕ, ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      ∀ G : SimpleGraph (Fin n), HighGirth G (2*k) →
      ∃ b, Compress (blow G t) (2*k-1) f b ∧
        (R*b)^k ≤ n^(k+1)*(t^2)^k := by
  obtain ⟨T,hT⟩ := choose_groups R
  refine ⟨T,?_⟩
  intro t ht
  obtain ⟨hp,q,hq,hqt,hq'⟩ := hT t ht
  refine ⟨hp,?_⟩
  intro f
  obtain ⟨N,hN⟩ := tiny (4*R*(1+2*f)) k
  refine ⟨max N t,?_⟩
  intro n hn
  have htn : t ≤ n := by omega
  obtain ⟨hn',hn''⟩ := hN n (by omega)
  refine ⟨hn',?_⟩
  intro G hg
  have hb : Fintype.card (Fin n)*t+1 ≤ 2^(2*width n) := by
    rw [Fintype.card_fin,mul_comm 2,pow_mul,sq]
    have hw := width_spec n
    exact Nat.lt_of_lt_of_le (by nlinarith : n*t < (n+1)*(n+1))
      (Nat.mul_le_mul hw hw)
  have hc := compress G t q f (2*k-1) _ _ (by omega) hq hqt (width_spec t) hb
  rw [Fintype.card_fin] at hc
  have hm := base_bound G k (by omega) hg
  rw [Fintype.card_fin] at hm
  exact ⟨_,hc,rate_arithmetic n _ t q f k R hn'' hm hp htn hq'⟩

theorem normalized (k d f n t b C : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hn : 0 < n) (ht : 0 < t) (hf : t^d ≤ f)
    (hc : ((C+1)*b)^k ≤ n^(k+1)*(t^2)^k) :
    C*b^(k*d) < f^(k-1)*(n*t)^((k+1)*d) := by
  have hx : d*(k-1) + (k+1)*d = 2*(k*d) := by
    rw [Nat.mul_comm d, ← Nat.add_mul, show k-1+(k+1) = 2*k by omega, mul_assoc]
  have hY : ((C+1)*b)^(k*d) ≤ f^(k-1)*(n*t)^((k+1)*d) := by
    calc
      _ ≤ (n^(k+1)*(t^2)^k)^d := by rw [pow_mul]; exact Nat.pow_le_pow_left hc d
      _ = (t^d)^(k-1)*(n*t)^((k+1)*d) := by
        rw [mul_pow,mul_pow n t,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← hx,pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)
  by_cases hb : b = 0
  · have hf' : 0 < f := lt_of_lt_of_le (by positivity) hf
    rw [hb,zero_pow (by positivity : k*d ≠ 0),mul_zero]
    positivity
  apply lt_of_lt_of_le _ hY
  rw [mul_pow]
  have hC : C < (C+1)^(k*d) := by
    exact lt_of_lt_of_le (Nat.lt_succ_self C) (by
      simpa using Nat.pow_le_pow_right (show 0 < C+1 by omega) (show 1 ≤ k*d by nlinarith))
  exact Nat.mul_lt_mul_of_pos_right hC (by positivity)

/-- For each proposed uniform lower constant and each fixed k, eventually
in f, then eventually in the base order, every known high-girth host in
Appendix C admits a shorter code on its entire subgraph family. -/
theorem host_uniform_fails (k C : ℕ) (hk : 2 ≤ k) :
    ∃ F : ℕ, ∀ f ≥ F, ∃ N : ℕ, ∀ n ≥ N,
      ∀ G : SimpleGraph (Fin n), HighGirth G (2*k) →
        let t := copies .edge k f
        let d := scale .edge k
        ∃ b, Compress (blow G t) (2*k-1) f b ∧
          C*b^(k*d) < f^(k-1)*(n*t)^((k+1)*d) := by
  obtain ⟨T,hT⟩ := host_rate k (C+1) hk
  refine ⟨max (2*T) (T*T),?_⟩
  intro f hf
  have ht : T ≤ copies .edge k f := by
    by_cases hx : k = 2
    · simp only [copies,hx,ite_true]; omega
    · simp only [copies,ite_eq_right hx]
      exact Nat.le_sqrt.mpr (by omega)
  obtain ⟨hp,ha⟩ := hT _ ht
  obtain ⟨N,hN⟩ := ha f
  refine ⟨N,?_⟩
  intro n hn G hg
  obtain ⟨hn',hG⟩ := hN n hn
  obtain ⟨b,hb,hb'⟩ := hG G hg
  have hd : 1 ≤ scale .edge k := by by_cases h : k = 2 <;> simp [scale,h]
  have he : copies .edge k f ^ scale .edge k ≤ f := by
    by_cases hx : k = 2
    · simp only [copies,scale,hx,ite_true,pow_one]; omega
    · simpa [copies,scale,hx,sq] using Nat.sqrt_le f
  exact ⟨b,hb,normalized _ _ _ _ _ _ _ hk hd hn' hp he hb'⟩

/-- Quantitative failure of the host-subgraph argument. Even on the same
critical host where the two repaired models need m bits, the actual legal
input-edge model admits fewer than m/R bits. Here m is the host edge count.
This quantifies over every dense base satisfying the displayed assumptions. -/
theorem separation (k C R : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) :
    ∃ F : ℕ, ∀ f ≥ F, ∃ N : ℕ, ∀ n ≥ N,
      ∀ G : SimpleGraph (Fin n), HighGirth G (2*k) →
      n^(k+1) ≤ C * G.edgeFinset.card^k →
        let J := blow G (copies .edge k f)
        Critical J .edge f (2*k-1) ∧ SubgraphBound J .edge (2*k-1) f ∧
          BinaryBound J .edge (2*k-1) f ∧ ¬ InputBound J .edge (2*k-1) f ∧
          ∃ b, Compress J (2*k-1) f b ∧ R*b < J.edgeFinset.card := by
  let d := scale .edge k
  let A := 4^(k-1)*C^d
  obtain ⟨F,hF⟩ := host_uniform_fails k (A*R^(k*d)) hk
  refine ⟨max F 1,?_⟩
  intro f hf
  obtain ⟨N,hN⟩ := hF f (by omega)
  refine ⟨N,?_⟩
  intro n hn G hg hm
  obtain ⟨b,hb,hb'⟩ := hN n hn G hg
  have hcrit := critical_all hg .edge f
  have hd := large_blowup (k := k) (d := d) (by omega)
    (copies_spec .edge k f (by omega)).2 hm
  have hs : R*b < (blow G (copies .edge k f)).edgeFinset.card := by
    rw [edge_count]
    by_contra! h
    have hu := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h (k*d))
    rw [mul_pow R b,← mul_assoc] at hu
    exact (not_lt_of_ge (hd.trans hu)) hb'
  exact ⟨hcrit,hcrit.subgraph_bound,hcrit.binary_bound,
    disprove hb (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hR) hs),b,hb,hs⟩

/-- Unconditionally instantiated at stretch three on every sufficiently
large base order. This is a family of counterexamples to InputBound for
the paper's hosts, without any assumption on extremal graph existence. -/
theorem stretch_three (R : ℕ) (hR : 1 ≤ R) :
    ∃ F : ℕ, ∀ f ≥ F, ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      HighGirth G 4 ∧ n^3 ≤ 4096 * G.edgeFinset.card^2 ∧
      let J := blow G ((f+1)/2)
      Critical J .edge f 3 ∧ SubgraphBound J .edge 3 f ∧ BinaryBound J .edge 3 f ∧
        ¬ InputBound J .edge 3 f ∧ ∃ b, Compress J 3 f b ∧ R*b < J.edgeFinset.card := by
  obtain ⟨F,hF⟩ := separation 2 4096 R (by decide) hR
  refine ⟨F,?_⟩
  intro f hf
  obtain ⟨N,hN⟩ := hF f hf
  refine ⟨max N 16,?_⟩
  intro n hn
  obtain ⟨G,hg,hm⟩ := lemma4 n (by omega)
  exact ⟨G,hg,hm,hN n (by omega) G hg hm⟩

end FixedStretch.Grouping
