import Directed.Harmonic
noncomputable section
namespace Directed.Adaptive
open Finset Witness
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w d : Weights V} {B F : ℝ}
  {G : V → V → Prop} [DecidableRel G] {D : ℕ}

def high (G : V → V → Prop) (F : ℝ) (P : Finset (Pair V)) (U : Finset V)
    (d : Weights V) (k : ℕ) :=
  univ.filter fun p : Pair V => Rel G U p.1 p.2 ∧ 2^k ≤ F*Q P d p
def potential (G : V → V → Prop) (F : ℝ) (D : ℕ) (P : Finset (Pair V))
    (U : Finset V) (d : Weights V) :=
  ∑ k ∈ range (3*D+1), H (high G F P U d k).card

omit [LinearOrder V] [DecidableRel G] in
theorem bounds (hd : Fintype.card V ≤ 2^D) :
    0 ≤ potential G F D P U d ∧ potential G F D P U d ≤ bank D := by
  refine ⟨sum_nonneg fun _ _ => H_nn _,?_⟩
  have ht (k : ℕ) : (high G F P U d k).card ≤ 2^(D+D) := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod,pow_add]; gcongr
  exact (sum_le_sum (s := range (3*D+1)) fun k _ => H_le (ht k)).trans_eq
    (by simp only [bank,nsmul_eq_mul,sum_const,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; ring)

omit [Fintype V] [LinearOrder V] in
theorem Q_shrink (d : Weights V) (P' : Finset (Pair V)) (hs : P' ⊆ P) (p : Pair V) :
    Q P' d p ≤ Q P d p :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_left _ _)

theorem shrink_high (v : OK G P U w B) (hf : 0 ≤ F) (x : Step V) (hx : x.1 ∈ P) (k : ℕ) :
    let d := dist G w
    let L := high G F P U d k
    let R := high G F (P.erase x.1) (U \ loss U w d x) d k
    R.card + (gone L d x).card ≤ L.card := by
  intro d L R
  have hg : gone L d x ⊆ L := filter_subset ..
  have hs : R ⊆ L \ gone L d x := by
    intro p hp
    obtain ⟨_,rel,hh⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,rel.mono sdiff_subset,hh.trans
      (mul_le_mul_of_nonneg_left (Q_shrink d _ (erase_subset _ _) _) hf)⟩,?_⟩
    intro e
    obtain ⟨_,h1,h2⟩ := mem_filter.mp e
    have edge := fun j : ↥P => (Program.metric_label (v.nn j) (v.far j)).edge
    have bad : ∀ y ∈ U \ loss U w d x, ¬ Slice (w x.1) (d x.1) x.2 y := by
      intro y hy sl
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,sl⟩)
    rcases separate (edge ⟨x.1,hx⟩) rel.2.2 h1 h2 with sl | ⟨y,hy,sl⟩
    · exact bad _ rel.1 sl
    · exact bad y hy sl
  have he := card_le_card hs
  rw [card_sdiff_of_subset hg] at he
  have ht := card_le_card hg
  omega

theorem saving (v : OK G P U w B) (hf : 0 ≤ F) (k : ℕ) (hk : k ∈ range (3*D+1))
    (x : Step V) (hx : x.1 ∈ P) :
    let d := dist G w
    let L := high G F P U d k
    ((gone L d x).card:ℝ) ≤ L.card *
      (potential G F D P U d - potential G F D (P.erase x.1) (U \ loss U w d x) d) := by
  intro d L
  rw [potential,potential,← sum_sub_distrib]
  refine (H_drop (shrink_high v hf x hx k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply single_le_sum _ hk
  intro j _
  exact sub_nonneg.mpr (H_mono (le_trans (Nat.le_add_right ..) (shrink_high v hf x hx j)))

omit [LinearOrder V] in
theorem covered_mean (T : Trial P w d) (F : ℝ) (k : ℕ) (G : V → V → Prop) (U : Finset V) :
    let L := high G F P U d k
    (L.card:ℝ)*2^k ≤ F*((P.card:ℝ)*T.law.mean (fun x => ((gone L d x).card:ℝ))) := by
  intro L
  rw [T.cover,mul_sum]
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := L) (fun _ h => (mem_filter.mp h).2.2)
end Directed.Adaptive
