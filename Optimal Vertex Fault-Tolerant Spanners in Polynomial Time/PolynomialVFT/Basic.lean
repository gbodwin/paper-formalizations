import PolynomialVFT.Tails
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f : ℕ} [NeZero f]

/-- The weighted distance test in Algorithm 1, via nonexistence of a cheap
walk. Both orientations have the same value in an undirected graph. -/
def miss (w : Sym2 V → ℝ) (t : ℕ) (E : Labels V) (e : Sym2 V) (S : Finset V) :=
  ¬ ∃ u v, s(u,v) = e ∧ ∃ p : (edgeGraph E).Walk u v,
    Inside S p ∧ walkWeight w p ≤ (t : ℝ)*w e

def event (w : Sym2 V → ℝ) (t : ℕ) (E : Labels V) (e : Sym2 V) (r : Draw V f) :=
  miss w t E e (force e r)

abbrev Tape (V : Type) (f n : ℕ) := Sym2 V → Fin (16*n) → Draw V f

def basic (w : Sym2 V → ℝ) (t : ℕ) {n : ℕ} (r : Tape V f n) : Test V :=
  fun E e => 16*n ≤ 4*trials (event w t E e) (r e)

def Reliable {A : Type} [Fintype A] (P : A → Prop) (b : Prop) :=
  (Fintype.card A ≤ 2*count P → b) ∧ (b → Fintype.card A ≤ 8*count P)

theorem need {w : Sym2 V → ℝ} {t : ℕ} {E : Labels V} {e : Sym2 V}
    (h : ¬ Covered (edgeGraph E) w t f e) :
    Fintype.card (Draw V f) ≤ 2*count (event (f := f) w t E e) := by
  obtain ⟨F,hF,hend,hbad⟩ := not_covered_witness h
  refine (avoidance F hF).trans (Nat.mul_le_mul_left _ (count_mono ?_))
  intro r hr
  rintro ⟨u,v,he,p,hp,hw⟩
  refine (hbad u v he p ?_).not_ge hw
  intro x hx hxF
  rcases mem_union.mp (hp x hx) with he | he
  · exact hend x hxF (by simpa using he)
  · exact Finset.disjoint_left.mp hr hxF he

omit [DecidableEq V] in
theorem trim_size (r : Draw V f) : f*(trim r).card ≤ 64*Fintype.card V := by
  unfold trim
  split
  · assumption
  · simp

theorem frequency {w : Sym2 V → ℝ} {t : ℕ} {E : Labels V} {e : Sym2 V}
    (hn : f ≤ Fintype.card V) (he : ¬ e.IsDiag) (hw : 0 ≤ w e)
    (hs : ∀ d ∈ E, w d ≤ w e)
    (h : Fintype.card (Draw V f) ≤ 8*count (event (f := f) w t E e)) :
    Fintype.card (Draw V f) ≤ 64*f^2 * count (fun r : Draw V f => Votes t (trim r) E e) := by
  let P := fun S : Finset V => miss w t E e S ∧ f*S.card ≤ 64*Fintype.card V
  let B := fun r : Draw V f => 64*Fintype.card V < f*(force e r).card
  have ha : count (event (f := f) w t E e) ≤
      count (fun r : Draw V f => P (force e r)) + count B := by
    refine le_trans (count_mono ?_) (count_or _ _)
    intro r hr
    exact or_iff_not_imp_right.mpr fun hb => ⟨hr,le_of_not_gt hb⟩
  have hb : 16*count B ≤ Fintype.card (Draw V f) := large_rare hn e he
  have hh : Fintype.card (Draw V f) ≤ 16 * count (fun r : Draw V f => P (force e r)) := by
    omega
  rw [← conditional e he P, ← mul_assoc,show 16*(2*f)^2 = 64*f^2 by ring] at hh
  refine hh.trans (Nat.mul_le_mul_left _ (count_mono ?_))
  intro r hr
  have hsmall := hr.2.2
  simp only [trim,hsmall,↓reduceIte]
  refine ⟨hr.1,?_⟩
  rintro ⟨u,v,huv,p,hp,hl⟩
  have hl' : (p.length : ℝ) ≤ t := by exact_mod_cast hl
  exact hr.2.1 ⟨u,v,huv,p,hp,(walkWeight_le w p (w e) (fun d hd =>
    hs d ((mem_edgeGraph _ _).mp (p.edges_subset_edgeSet hd)).1)).trans
      (mul_le_mul_of_nonneg_right hl' hw)⟩

def accurate (G : SimpleGraph V) (w : Sym2 V → ℝ) (t f : ℕ) [NeZero f] (T : Test V) :=
  ∀ e ∈ G.edgeSet, let E := before T e (greedyInput G w)
    Reliable (event (f := f) w t E e) (T E e)

theorem basic_bound (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k : ℕ) (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) (T : Test V)
    (h : accurate G w (2*k-1) f T) :
    Result G (output G w T) w k f (2*64*64^2) := by
  constructor
  · apply stretch_of_test G w T _ _ (by omega) hw
    exact fun e he hc => (h e he).1 (need hc)
  · apply size_of_votes G w T k f 64 64 hk (NeZero.pos f) (trim (V := V) (f := f)) trim_size
    intro e he
    have hi := input_mem he
    have hv := (h e hi).2 ((greedy_step G w T hi).2.mp he)
    exact frequency hn (G.not_isDiag_of_mem_edgeFinset (mem_edgeFinset.mpr hi))
      (hw e) (fun _ hd => earlier (greedyInput_sorted G w) hd) hv

end PolynomialVFT
