import Oracle.Draws

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {s : ℕ}

def Safe (G : SimpleGraph V) (s : ℕ) (A B : Finset V) :=
  ∀ w, w ∉ B → s*(cluster G A w).card ≤ Fintype.card V

def active (G : SimpleGraph V) (A B W : Finset V) := W.biUnion (better B A G)

omit [Fintype V] in
theorem shrink (h : B.Nonempty) (G : SimpleGraph V) (A W : Finset V) {p : ℕ} (hw : W.card ≤ p) :
    (draws h (2*p)).E G (fun Y => ((active G (A ∪ Y) B W).card:ℚ)) ≤ B.card/2 := by
  apply le_trans (b := (draws h (2*p)).E G
    (fun Y => ∑ z ∈ W, ((better B Y G z).card:ℚ)))
  · apply Program.mono
    intro Y
    have a : active G (A ∪ Y) B W ⊆ W.biUnion (better B Y G) := by
      intro x hx
      obtain ⟨z,hz,he⟩ := mem_biUnion.mp hx
      obtain ⟨xb,cl⟩ := mem_filter.mp he
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨xb,fun b hb => cl b (mem_union_right _ hb)⟩⟩
    exact_mod_cast (card_le_card a).trans card_biUnion_le
  · rw [Program.sumE _ W (fun z Y => ((better B Y G z).card:ℚ))]
    apply (sum_le_card_nsmul W _ _ (fun z _ => fewer h (2*p) G z)).trans
    rw [nsmul_eq_mul,← mul_div_assoc]
    push_cast
    have l : (W.card:ℚ) ≤ p := by exact_mod_cast hw
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℚ) B.card)]

theorem half_block (x : ℚ) (lo : 0 ≤ x) (_hi : x ≤ 1) (s : ℕ) (h : 1 ≤ s*(1-x)) :
    x^s ≤ 1/2 := by
  have aux (k : ℕ) : x^k*(1+k*(1-x)) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ,mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (show (0:ℚ) ≤ k+1 by positivity) (sq_nonneg (1-x))]
  nlinarith [aux s,mul_le_mul_of_nonneg_left h (pow_nonneg lo s)]

def δ (l : ℕ) := (1/2:ℚ)^l
theorem δpos (l) : 0 < δ l := by unfold δ; positivity

theorem escape (h : (univ : Finset V).Nonempty) (w : V) (l : ℕ)
    (big : Fintype.card V < s*(cluster G A w).card) :
    (draws h (s*l)).E G (fun W => bit (∀ z ∈ W, ¬Closer G A w z)) ≤ δ l := by
  rw [misses,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply half_block _ (by positivity)
  · apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr h)).mpr
    rw [one_mul]
    exact_mod_cast card_le_card (filter_subset _ _)
  · let Y := univ.filter fun z => ¬Closer G A w z
    have eq : Y.card + (cluster G A w).card = (univ : Finset V).card := by
      rw [Nat.add_comm]
      exact card_filter_add_card_filter_not (Closer G A w)
    have n : (0:ℚ) < (univ : Finset V).card := by exact_mod_cast card_pos.mpr h
    have e : (Y.card:ℚ) + (cluster G A w).card = (univ : Finset V).card := by exact_mod_cast eq
    rw [← card_univ] at big
    have b : ((univ : Finset V).card:ℚ) < s*((cluster G A w).card:ℚ) := by exact_mod_cast big
    change 1 ≤ (s:ℚ)*(1-(Y.card:ℚ)/(univ : Finset V).card)
    field_simp
    nlinarith

theorem safe_risk (h : (univ : Finset V).Nonempty) (ok : Safe G s A B) (Y : Finset V) (l : ℕ) :
    (draws h (s*l)).E G (fun W => bit (¬Safe G s (A ∪ Y) (active G (A ∪ Y) B W))) ≤
      (Fintype.card V:ℚ)*δ l := by
  let F (w : V) (W : Finset V) := bit (Fintype.card V < s*(cluster G (A ∪ Y) w).card ∧
    ∀ z ∈ W, ¬Closer G (A ∪ Y) w z)
  apply le_trans (b := (draws h (s*l)).E G (fun W => ∑ w, F w W))
  · apply Program.mono
    intro W
    have p (w) (_ : w ∈ (univ : Finset V)) : 0 ≤ F w W := bit₀ _
    by_cases e : Safe G s (A ∪ Y) (active G (A ∪ Y) B W)
    · simpa [bit,e] using sum_nonneg p
    unfold Safe at e
    push Not at e
    obtain ⟨w,out,big⟩ := e
    have wb : w ∈ B := by
      by_contra n
      have sub : cluster G (A ∪ Y) w ⊆ cluster G A w := by
        intro z hz
        exact mem_filter.mpr ⟨mem_univ _,fun a ha => (mem_filter.mp hz).2 a (mem_union_left _ ha)⟩
      exact big.not_ge ((Nat.mul_le_mul_left s (card_le_card sub)).trans (ok w n))
    have miss : ∀ z ∈ W, ¬Closer G (A ∪ Y) w z :=
      fun z hz c => out (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨wb,c⟩⟩)
    apply (bit₁ _).trans
    apply le_trans _ (single_le_sum p (mem_univ w))
    unfold F bit
    rw [ite_eq_left (And.intro big miss)]
  · rw [Program.sumE _ _ F,← card_univ,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro w _
    by_cases big : Fintype.card V < s*(cluster G (A ∪ Y) w).card
    · simpa [F,big] using escape h w l big
    · simpa [F,big,bit] using (δpos l).le

end
end Oracle
