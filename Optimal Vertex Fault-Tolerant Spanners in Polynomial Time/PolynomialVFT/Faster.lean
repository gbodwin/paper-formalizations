import PolynomialVFT.Reuse
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f b : ℕ} [NeZero f]

def decode (x : Fin f → Option V) := univ.filter (fun v => ∃ i, x i = some v)

omit [NeZero f] in
theorem encode_faults (F : Finset V) (hf : F.card ≤ f) :
    ∃ x : Fin f → Option V, decode x = F := by
  let e : F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  let x := fun i : Fin f =>
    if hi : i.val < F.card then some (e.symm ⟨i.val,hi⟩).val else none
  refine ⟨x,?_⟩
  ext v
  simp only [decode,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold x at hi
    split at hi
    · rw [← Option.some.inj hi]
      exact Subtype.property _
    · contradiction
  · intro hv
    let j := e ⟨v,hv⟩
    refine ⟨Fin.castLE hf j,?_⟩
    simp [x,j]

def times (V : Type) [Fintype V] (f : ℕ) := depth V * (f+3) + 2

def valid (G : SimpleGraph V) (x : Batch V f b) :=
  ∀ e ∈ G.edgeSet, ∀ F : Finset V, F.card ≤ f → Disjoint F e.toFinset → success e F x

theorem lemma42 (G : SimpleGraph V) (hn : f ≤ Fintype.card V) :
    WHP (Fintype.card V) (valid (b := times V f) (f := f) G) := by
  let D := G.edgeFinset ×ˢ (univ : Finset (Fin f → Option V))
  let P := fun j : Sym2 V × (Fin f → Option V) => fun x : Batch V f (times V f) =>
    (decode j.2).card ≤ f ∧ Disjoint (decode j.2) j.1.toFinset ∧ ¬success j.1 (decode j.2) x
  have hN : Fintype.card V + 1 ≤ 2^depth V := Nat.lt_pow_succ_log_self (by decide) _
  have ht : Fintype.card V * D.card ≤ 2^(depth V*(f+3)) := by
    unfold D
    rw [card_product,card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
      pow_mul,pow_add]
    apply le_trans (Nat.mul_le_mul (Nat.le_of_succ_le hN)
      (Nat.mul_le_mul ((edges G).trans (Nat.pow_le_pow_left (Nat.le_of_succ_le hN) _))
        (Nat.pow_le_pow_left hN _)))
    exact le_of_eq (by ring)
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (union_bound D P _ _ (by positivity) ht ?_)
  · intro x hx
    by_contra hh
    apply hx
    intro e he F hF hd
    obtain ⟨z,rfl⟩ := encode_faults F hF
    exact of_not_not (fun h => hh ⟨(e,z),mem_product.mpr
      ⟨mem_edgeFinset.mpr he,mem_univ _⟩,hF,hd,h⟩)
  · rintro ⟨e,z⟩ hj
    have he := G.not_isDiag_of_mem_edgeFinset (mem_product.mp hj).1
    by_cases hi : (decode z).card ≤ f ∧ Disjoint (decode z) e.toFinset
    · exact le_trans (Nat.mul_le_mul_left _ (count_mono (fun _ h => h.2.2)))
        (per_pair e he (decode z) hi.1 hi.2 hn _)
    have hz : count (P (e,z)) = 0 := by
      rw [count_def,card_eq_zero,eq_empty_iff_forall_notMem]
      exact fun _ h => hi ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
    simp [hz]

def limited (r : Draw V f) :=
  if f*(sample r).card ≤ 8192*Fintype.card V then sample r else ∅

theorem lemma43 (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k : ℕ) (hk : 1 ≤ k) (x : Batch V f b) (hx : valid G x) :
    Stretch G (output G w (fast (sample ∘ x) (2*k-1) 32)) w (2*k-1) f := by
  apply stretch_of_test _ _ _ _ _ (by omega) hw
  intro e he hc
  obtain ⟨F,hF,hend,hvote⟩ := votes_of_failure (hw e)
    (fun _ hd => earlier (greedyInput_sorted G w) hd) hc
  obtain ⟨hu,hl,_⟩ := hx e he F hF hend
  unfold fast
  rw [no_eq]
  refine le_trans (b := 32*trials (avoid e F) x) ?_
    (Nat.mul_le_mul_left _ (count_mono fun i hi => hvote _ hi.1 hi.2))
  change trials (both e) x ≤ _
  omega

theorem lemma44 (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (hk : 1 ≤ k) (x : Batch V f b) (hx : valid G x) (hb : 0 < b) :
    (output G w (fast (sample ∘ x) (2*k-1) 32)).edgeFinset.card^k ≤
      (2*2048*8192^2)^k*f^(k-1)*(Fintype.card V)^(k+1) := by
  have : NeZero (amount f b) := ⟨by have hf := NeZero.pos f; unfold amount; positivity⟩
  let T := fast (sample ∘ x) (2*k-1) 32
  apply size_of_votes G w T k f 8192 2048 hk (NeZero.pos f) (limited ∘ x)
  · intro i
    simp only [Function.comp_apply,limited]
    split
    · assumption
    · simp
  intro e he
  let E := before T e (greedyInput G w)
  have h := (greedy_step G w T (input_mem he)).2.mp he
  change hits (sample ∘ x) e ≤ 32 * no (sample ∘ x) (2*k-1) E e at h
  rw [no_eq] at h
  obtain ⟨_,hl,hb'⟩ := hx e (input_mem he) ∅ (by simp) (by simp)
  let P := fun i => Votes (2*k-1) (limited (x i)) E e
  have hm : 256*b ≤ hits (sample ∘ x) e :=
    hl.trans (count_mono fun _ h => h.1)
  have ho : count (fun i => Votes (2*k-1) ((sample ∘ x) i) E e) ≤
      count P + trials (big e) x := by
    refine le_trans (count_mono ?_) (count_or _ _)
    intro i hi
    by_cases hh : f*(sample (x i)).card ≤ 8192*Fintype.card V
    · exact Or.inl (by simpa [P,limited,hh] using hi)
    · exact Or.inr ⟨hi.1,lt_of_not_ge hh⟩
  have hp : 4*b ≤ count P := by omega
  rw [Fintype.card_fin]
  change amount f b ≤ 2048*f^2 * count P
  apply le_trans _ (Nat.mul_le_mul_left (2048*f^2) hp)
  unfold amount
  exact le_of_eq (by ring)

/-- Algorithm 2 without conditioning, truncation or retries in the algorithm. -/
theorem theorem11 (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k : ℕ) (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) :
    WHP (Fintype.card V) (fun x : Batch V f (times V f) =>
      Result G (output G w (fast (sample ∘ x) (2*k-1) 32)) w k f (2*2048*8192^2)) := by
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_)) (lemma42 G hn)
  intro x hx hv
  exact hx ⟨lemma43 G w hw k hk x hv,lemma44 G w k hk x hv (by unfold times; omega)⟩
end PolynomialVFT
