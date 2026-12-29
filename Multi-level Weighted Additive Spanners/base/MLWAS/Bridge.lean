import MLWAS.Pairwise
import Mathlib.Data.ENat.Basic
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


def distance (G : Graph V) (H : Edges V) (x y : V) : ℕ∞ :=
  if h : ∃ k, Walk G H x y k then ↑(Nat.find h) else ⊤

theorem distance_le {k : ℕ} :
    distance G H x y ≤ (k:ℕ∞) ↔ ∃ i, Walk G H x y i ∧ i ≤ k := by
  unfold distance
  split
  next h =>
    rw [ENat.natCast_le_natCast]
    exact ⟨fun l => ⟨_,Nat.find_spec h,l⟩,fun ⟨i,p,hi⟩ => (Nat.find_min' h p).trans hi⟩
  next h =>
    exact ⟨fun q => ((ENat.natCast_lt_top k).not_ge q).elim,fun ⟨i,p,_⟩ => (h ⟨i,p⟩).elim⟩

theorem distance_iff {B : ℕ} :
    Covers G H B x y ↔ distance G H x y ≤ distance G G.E x y + B := by
  constructor
  · intro h
    conv_rhs => lhs; unfold distance
    split
    next r =>
      rw [← ENat.natCast_add]
      exact distance_le.mpr (h _ (Nat.find_spec r))
    next => simp
  · intro h k p
    apply distance_le.mp
    rw [ENat.natCast_add]
    exact h.trans (add_le_add_left (distance_le.mpr ⟨_,p,le_rfl⟩) _)

/-- Exact successful-demand event needed from Algorithm 3's prefix/suffix
    and hub sampling stage, before calling a subsetwise solver. -/
def SampleHit (G : Graph V) (H : Edges V) (R : Finset V) (x y : V) : Prop :=
  ∀ d, Walk G G.E x y d →
    (∃ j, Walk G H x y j ∧ j ≤ d) ∨
    ∃ a ∈ R, ∃ b ∈ R, ∃ u v i j k, Walk G H x u i ∧ Walk G G.E u v j ∧
      Walk G H v y k ∧ i+j+k ≤ d ∧ s(a,u) ∈ H ∧ s(b,v) ∈ H

variable [Fintype V]

theorem sample_substitution {R : Finset V} (sub : H ⊆ G.E)
    (hit : SampleHit G H R x y) :
    Covers G (H ∪ solve G R) (6*G.W) x y ∧ H ∪ solve G R ⊆ G.E ∧
    ((H ∪ solve G R).card:ℝ) ≤ H.card + 24 * Fintype.card V * G.W * Real.sqrt R.card := by
  obtain ⟨sp,sz⟩ := subsetwise G R
  have sk := union_subset sub sp.1
  have ss : Spans G (H ∪ solve G R) (2*G.W) R :=
    ⟨sk,fun a ha b hb => (sp.2 a ha b hb).mono subset_union_right⟩
  refine ⟨?_,sk,?_⟩
  · intro d w
    rcases hit d w with ⟨j,r,hj⟩|⟨a,ha,b,hb,u,v,i,j,k,p,q,r,h,ax,by'⟩
    · exact ⟨_,r.mono subset_union_left,by omega⟩
    obtain ⟨l,t,hl⟩ := detour subset_union_left ss ha hb ax by' q
    exact ⟨_,((p.mono subset_union_left).append t).append (r.mono subset_union_left),by omega⟩
  · apply (Nat.cast_le.mpr (card_union_le ..)).trans
    rw [Nat.cast_add]
    exact add_le_add le_rfl sz

theorem printed_size (G : Graph V) (S : Finset V) (hw : 1 ≤ G.W) (hs : 1 ≤ S.card)
    (ht : 0 < printed G S) :
    Spans G (construct G S ht) (2*G.W) S ∧
    ((construct G S ht).card:ℝ) ≤
      24 * Fintype.card V * G.W * Real.sqrt ((S.card:ℝ) * G.W) := by
  obtain ⟨ok,c⟩ := construct_spec G S ht
  refine ⟨ok,?_⟩
  let r := Real.sqrt ((S.card:ℝ) * G.W)
  let t := printed G S
  let n := Fintype.card V
  let m := (construct G S ht).card
  have w : (1:ℝ) ≤ G.W := by exact_mod_cast hw
  have s : (1:ℝ) ≤ S.card := by exact_mod_cast hs
  have r1 : 1 ≤ r := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le s w)
  have lo : r ≤ t := Nat.le_ceil r
  have hi : (t:ℝ) ≤ 2*r := (Nat.ceil_lt_add_one (zero_le_one.trans r1)).le.trans (by linarith)
  have ts := r1.trans lo
  have bound : (S.card:ℝ)*(2*G.W+1)*(2*G.W+1) ≤ 9*G.W*(t:ℝ)^2 := by
    calc
      _ ≤ (S.card:ℝ)*(3*G.W)*(3*G.W) := by gcongr <;> linarith
      _ = 9*G.W*r^2 := by unfold r; rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by gcongr
  have cc : (m:ℝ)*t ≤ n*((t:ℝ)*t+(t+1)*t + S.card*(2*(G.W:ℝ)+1)*(2*G.W+1)) := by
    exact_mod_cast c
  change (m:ℝ) ≤ 24*n*G.W*r
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le ts)
  calc
    _ ≤ _ := cc
    _ ≤ (n:ℝ) * (12 * G.W * t * t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right w (sq_nonneg (t:ℝ))]
    _ = 12*(n:ℝ)*G.W*t*t := by ring
    _ ≤ 12*(n:ℝ)*G.W*(2*r)*t := by gcongr
    _ = _ := by ring

end
end MLWAS
