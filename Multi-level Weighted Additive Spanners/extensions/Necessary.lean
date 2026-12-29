import Spending
import Purge
namespace MLWAS.Spending
open Finset Layer
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {H F K : Edges V} {A : Family V}
  {S : Finset V} {t r : ℕ}

theorem charged (ph : Phase G t univ A H) (tr : Pass G A H (requests S) K r) :
    Spans G K (2*G.W) S ∧ r ≤ K.card ∧
    (K.card-r) * t ≤ Fintype.card V * (t*t+(t+1)*t+S.card*(2*G.W+1)) := by
  obtain ⟨sub,diam,miss⟩ := ph.valid
  have ready : Ready G A H := ⟨sub,diam,fun a => miss a (mem_univ _)⟩
  obtain ⟨_,ok,low,high,cov⟩ := tally ready tr Subset.rfl
  obtain ⟨clusters,init⟩ := ph.count
  rw [card_univ] at clusters init
  refine ⟨⟨ok.sub,?_⟩,by omega,?_⟩
  · intro a ha b hb
    by_cases e : a = b
    · subst a; exact Covers.self
    exact cov a b (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,e⟩,rfl⟩)
  have l : (reached G A S K).card ≤ S.card * A.card * (2*G.W+1) := by
    apply (card_filter_le ..).trans
    simp [slots]
  have sz : K.card - r ≤ Fintype.card V*t + Fintype.card V*(t+1) +
      S.card*A.card*(2*G.W+1) := by omega
  apply (Nat.mul_le_mul_right t sz).trans
  rw [Nat.mul_add (Fintype.card V) _ (S.card * _), Nat.add_mul _ (S.card * _ * _)]
  apply Nat.add_le_add
  · exact le_of_eq (by ring)
  · convert Nat.mul_le_mul_right (S.card*(2*G.W+1)) clusters using 1
    ring

theorem price (ht : 0 < printed G S) {m : ℕ}
    (c : m * printed G S ≤ Fintype.card V * (printed G S*printed G S+
      (printed G S+1)*printed G S+S.card*(2*G.W+1))) :
    (m:ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W) := by
  let n := Fintype.card V
  let t := printed G S
  let z := Real.sqrt ((S.card:ℝ)*G.W)
  have pos : 0 < (S.card:ℝ)*G.W := Real.sqrt_pos.mp (Nat.ceil_pos.mp ht)
  have w : (1:ℝ) ≤ G.W := by
    have : 0 < G.W := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at pos
    exact_mod_cast this
  have a : (1:ℝ) ≤ S.card := by
    have : 0 < S.card := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at pos
    exact_mod_cast this
  have hp : 1 ≤ z := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le a w)
  have lo : z ≤ t := Nat.le_ceil z
  have hi : (t:ℝ) ≤ 2*z := (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith)
  have v : (S.card:ℝ)*(2*G.W+1) ≤ 3*(t:ℝ)^2 := by
    calc
      _ ≤ (S.card:ℝ)*(3*G.W) := by gcongr; linarith
      _ = 3*z^2 := by unfold z; rw [Real.sq_sqrt pos.le]; ring
      _ ≤ _ := by gcongr
  have cc : (m:ℝ)*t ≤ n*((t:ℝ)*t+(t+1)*t + S.card*(2*(G.W:ℝ)+1)) := by
    exact_mod_cast c
  change (m:ℝ) ≤ 12*n*z
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (hp.trans lo))
  calc
    _ ≤ (n:ℝ)*(6*t*t) := by
      apply cc.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [hp.trans lo]
    _ = 6*(n:ℝ)*t*t := by ring
    _ ≤ 6*(n:ℝ)*(2*z)*t := by gcongr
    _ = _ := by ring

theorem bound (ht : 0 < printed G S) (ph : Phase G (printed G S) univ A H)
    (tr : Pass G A H (requests S) K r) :
    Spans G K (2*G.W) S ∧ r ≤ K.card ∧
    (K.card:ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W)+r := by
  obtain ⟨ok,le,c⟩ := charged ph tr
  refine ⟨ok,le,?_⟩
  rw [← sub_le_iff_le_add,← Nat.cast_sub le]
  exact price ht c

/-- A posteriori guarantee for each literal execution. -/
theorem original (ht : 0 < printed G S) (ph : Phase G (printed G S) univ A H)
    (p : Process G A H (requests S) K) :
    ∃ r, Pass G A H (requests S) K r ∧ Spans G K (2*G.W) S ∧
      r ≤ K.card ∧ (K.card:ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W)+r := by
  obtain ⟨r,tr⟩ := account p
  exact ⟨r,tr,bound ht ph tr⟩

/-- Skip covered pairs. All non-skipped pairs still use the printed comparison. -/
theorem skip_covered (G : Graph V) (S : Finset V) :
    ∃ K, Spans G K (2*G.W) S ∧
      (K.card:ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W) ∧
      (if 0 < printed G S then
        ∃ A H, Phase G (printed G S) univ A H ∧ Pass G A H (requests S) K 0
       else K = ∅) := by
  split
  next h =>
    obtain ⟨A,H,ph⟩ := cluster G univ h
    obtain ⟨K,q⟩ := free G A H (requests S)
    obtain ⟨ok,_,c⟩ := bound h ph q
    exact ⟨K,ok,by simpa using c,A,H,ph,q⟩
  next h =>
    have z := Guarded.uniform G S
    rw [Guarded.solve, dite_eq_right h] at z
    exact ⟨_,z.1,z.2,rfl⟩
end
end MLWAS.Spending
