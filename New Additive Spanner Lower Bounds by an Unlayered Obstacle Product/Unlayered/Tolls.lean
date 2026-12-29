import Unlayered.Alignment

namespace Unlayered.Product.Config
open Grid SimpleGraph
noncomputable section

variable (C : Config) (a : C.Demand)

def fee := ((len C.hi (C.label a) : ℝ) + (C.m+1))

/-- Local inequalities on the two finite grids. No mention of a shortest
path or a competing subgraph occurs in these assumptions. -/
structure Prices (gap : ℕ) where
  D : C.O → ℝ
  φ : C.I → ℝ
  enough : (gap : ℝ) ≤ C.fee a
  start : D (C.loc a 0) = 0
  finish : D (C.loc a (len C.ho a)) = len C.ho a * C.fee a
  zero : φ (C.input a) = 0
  step : ∀ s t, C.innerGraph.Adj s t → φ t ≤ φ s + 1
  forward : ∀ b i, i < len C.ho b →
    D (C.loc b (i+1)) + φ (C.input b) + gap ≤ D (C.loc b i) + φ (C.output b) + (C.m+1) ∨
    (D (C.loc b (i+1)) ≤ D (C.loc b i) + C.fee a ∧
     (D (C.loc b (i+1)) = D (C.loc b i) + C.fee a → b.2 = a.2) ∧
     φ (C.input b) + C.fee a ≤ φ (C.output b) + (C.m+1))
  backward : ∀ b i, i < len C.ho b →
    D (C.loc b i) + φ (C.output b) + gap ≤ D (C.loc b (i+1)) + φ (C.input b) + (C.m+1)

namespace Prices
variable {C a} {gap : ℕ} (P : C.Prices a gap) (H : SimpleGraph C.Node)

def Invariant (o : C.O) (s : C.I) (n : ℕ) :=
  P.D o + P.φ s + gap ≤ (n : ℝ) ∨
  ∃ k : ℕ, P.D o ≤ k*C.fee a ∧ k*C.fee a + P.φ s ≤ (n : ℝ) ∧
    (P.D o < k*C.fee a ∨ C.Prefix H a o s n)

theorem basic {o : C.O} {s : C.I} {n : ℕ} (h : P.Invariant H o s n) :
    P.D o + P.φ s ≤ (n : ℝ) := by
  rcases h with hh|⟨_,hd,hh,_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) gap]
  · linarith

theorem along {o : C.O} {s : C.I} {n : ℕ} (h : C.Travel H a o s n) :
    P.Invariant H o s n := by
  induction h with
  | start =>
    right
    exact ⟨0, by simp [P.start], by simp [P.zero], .inr (C.origin_prefix H a)⟩
  | @inner o s t n _ e he ih =>
    have hs := P.step s t e
    unfold Invariant at *
    rw [Nat.cast_add,Nat.cast_one]
    rcases ih with h|⟨k,hd,hk,hh⟩
    · left; linarith
    · right
      exact ⟨k,hd,by linarith,hh.imp_right fun h => C.extend_inner H a h e he⟩
  | @forward b i hi n _ ih =>
    have hbase := P.basic H ih
    have hm : ((n + (C.m + 1) : ℕ) : ℝ) = n + ((C.m : ℝ)+1) := by simp
    rcases P.forward b i hi with hh|⟨hd,he,hφ⟩
    · left; linarith
    rcases ih with h|⟨k,hk,hn,ha⟩
    · left; linarith
    · right
      have hfee : ((k+1 : ℕ) : ℝ)*C.fee a = k*C.fee a + C.fee a := by
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine ⟨k+1, by linarith, by linarith, ?_⟩
      rcases lt_or_eq_of_le hd with hlt|heq
      · left; linarith
      rcases ha with hlt|hp
      · left; linarith
      · exact .inr (C.extend_forward H a hi hp (he heq))
  | @backward b i hi n _ ih =>
    left
    have hh := P.backward b i hi
    have hbase := P.basic H ih
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith
  | @relax o s m n _ he ih =>
    have hh : (m : ℝ) ≤ n := by exact_mod_cast he
    rcases ih with h|⟨k,hk,hn,ha⟩
    · exact .inl (h.trans hh)
    · right
      refine ⟨k,hk,hn.trans hh,ha.imp_right ?_⟩
      rintro ⟨j,hj,ho,f,g,hf,hg,hb⟩
      exact ⟨j,hj,ho,f,g,hf,hg,hb.trans he⟩

include P in
theorem short (hH : H ≤ C.product) (p : H.Walk (C.pair a).1 (C.pair a).2)
    (hp : p.length < C.reference a + gap) : C.Aligned a H p.length := by
  have he : ((C.reference a : ℕ) : ℝ) = (len C.ho a : ℝ)*C.fee a := by
    simp [reference,fee]
  have hlt : (p.length : ℝ) < (C.reference a : ℝ) + gap := by exact_mod_cast hp
  rw [he] at hlt
  have hi := P.along H (C.contract H a hH p)
  unfold Invariant at hi
  rw [P.finish,P.zero] at hi
  rcases hi with hd|⟨k,_,hn,hk|hp'⟩
  · exfalso; linarith
  · have hf : 0 < C.fee a := by unfold fee; positivity
    have hc : len C.ho a < k := by exact_mod_cast (lt_of_mul_lt_mul_right hk hf.le)
    have hc' : (len C.ho a : ℝ)+1 ≤ k := by exact_mod_cast hc
    exfalso
    linarith [mul_le_mul_of_nonneg_right hc' hf.le, P.enough]
  · exact C.prefix_finish H a hp'

end Prices

/-- Reduction to grid-local inequalities on the actual product.
The short-path obligation in product_gap is discharged by contraction. -/
theorem lower {gap : ℕ}
    (hcopies : ∀ a : C.Demand, 2*gap ≤ len C.ho a)
    (prices : ∀ a : C.Demand, Nonempty (C.Prices a gap))
    (H : SimpleGraph C.Node) (hH : H ≤ C.product) (hs : 2*(edges H).card < C.mass) :
    ∃ p ∈ C.demands, C.product.Reachable p.1 p.2 ∧
      C.product.edist p.1 p.2 + gap ≤ H.edist p.1 p.2 := by
  apply C.product_gap hcopies _ H hH hs
  intro H hH a p _ hp
  obtain ⟨P⟩ := prices a
  exact P.short H hH p hp
end
end Unlayered.Product.Config
