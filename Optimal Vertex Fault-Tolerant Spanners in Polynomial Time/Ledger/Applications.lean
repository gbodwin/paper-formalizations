import Ledger.Votes
import Ledger.Linear
noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V] {f k n b : ℕ}

/-- The retained-vote arguments below reuse the counting parts of Basic,
Adaptive, Faster and Fast with the new lower-witness conclusion. -/
def sharp (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f C : ℕ) :=
  Result G H w k f C ∧ competitive (Fintype.card V) (2*k-1) f H.edgeFinset.card (2*C)

theorem first [NeZero f] (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) (hN : Fintype.card V ^ 3 ≤ 2^n) :
    WHP (Fintype.card V) (fun r : Tape V f n =>
      sharp G (output G w (basic w (2*k-1) r)) w k f (2*64*64^2)) := by
  let bad := fun e (r : Tape V f n) =>
    let T := basic w (2*k-1) r
    ¬Reliable (event (f := f) w (2*k-1) (before T e (greedyInput G w)) e)
      (T (before T e (greedyInput G w)) e)
  have hl : Fintype.card V * G.edgeFinset.card ≤ 2^n := by
    apply le_trans (Nat.mul_le_mul_left _ (edges G))
    rw [← pow_succ']
    exact hN
  have hnd := (greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (union_bound G.edgeFinset bad _ _ (by positivity) hl
      (fun e _ => adaptive_edge w _ _ hnd e))
  intro r hr
  by_contra hh
  apply hr
  let T := basic w (2*k-1) r
  have h : accurate G w (2*k-1) f T :=
    fun e he => of_not_not fun h => hh ⟨e,mem_edgeFinset.mpr he,h⟩
  refine ⟨basic_bound G w hw k hk hn T h,?_⟩
  apply votes G w T k f 64 64 hk (by decide) (trim (V := V) (f := f)) trim_size
  intro e he
  have hi := input_mem he
  have hv := (h e hi).2 ((greedy_step G w T hi).2.mp he)
  exact frequency hn (G.not_isDiag_of_mem_edgeFinset (mem_edgeFinset.mpr hi))
    (hw e) (fun _ hd => earlier (greedyInput_sorted G w) hd) hv


theorem second [NeZero f] (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) :
    WHP (Fintype.card V) (fun x : Batch V f (rounds V f) =>
      sharp G (fastOutput G w k x) w k f sizeC) := by
  refine le_trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    (count_mono ?_)) (valid_tail G hn)
  intro x hbad hx
  let b := rounds V f
  have he := enough V f
  have hb : 0 < b := by unfold b;omega
  apply hbad
  refine ⟨⟨lemma43 G w hw k hk x hx,lemma44 G w k hk x hx hb⟩,?_⟩
  have : NeZero (amount f b) := ⟨by have hf := NeZero.pos f; unfold amount; positivity⟩
  let T := fast (sample ∘ x) (2*k-1) 32
  apply votes G w T k f 8192 2048 hk (by decide) (limited ∘ x)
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


theorem third {I R : Type} [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {D : ℕ} {h : I → V → R}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : f ≤ Fintype.card V) (hh : Final G w k f D h) :
    sharp G (output G w (fast (bucketSets h) (2*k-1) (10*(2+2*D)))) w k f
      (2*(160*D^2*(10*(2+2*D)))*20^2) := by
  obtain ⟨hb,hc,hr,ho⟩ := hh
  refine ⟨ho,?_⟩
  have hs := design_hash hf hn hc hr
  rw [uncap hb] at hs
  let d := 10*(2+2*D)
  let S := bucketSets h
  let T := fast S (2*k-1) d
  rw [show 2 * (2*(160*D^2*(10*(2+2*D)))*20^2) =
    (160*D^2*d)*(2*20)^2 by unfold d;ring]
  apply votes G w T k f 20 (160*D^2*d) hk (by decide) S hs.small
  intro e he
  have h := (greedy_step G w T (input_mem he)).2.mp he
  unfold T fast at h
  rw [no_eq] at h
  have hl := hs.many e (G.not_isDiag_of_mem_edgeFinset (mem_edgeFinset.mpr (input_mem he)))
  exact (hl.trans (Nat.mul_le_mul_left _ h)).trans (by unfold T fast count; exact le_of_eq (by ring))

end PolynomialVFT.Ledger
