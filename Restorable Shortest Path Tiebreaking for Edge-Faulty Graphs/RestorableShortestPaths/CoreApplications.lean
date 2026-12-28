import RestorableShortestPaths.CoreSize
import RestorableShortestPaths.CoreDecoder

/-!
# Theorems 26, 30 and 31, including size bounds

We state fractional powers by raising both sides to the positive integer
A = 2^f. All quantities are nonnegative, so the resulting inequality is
equivalent to the usual root bound with an explicit constant depending
only on f. The cardinality is that of the actual output, including when
there are no sources. The decoder reads exactly two bit strings and the
fault list.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} [Fintype V] {G : Graph V} {ρ : Family V} {f : Nat}

namespace Counting

theorem factor_pos (f : Nat) : 0 < factor f := by
  induction f with
  | zero => exact Nat.zero_lt_one
  | succ f ih => rw [factor]; omega

private theorem choose_scale {n σ A : Nat} (hσ : 0 < σ) (hσn : σ ≤ n) (hA : 0 < A) :
    ∃ C, 0 < C ∧ σ * C ^ A ≤ n ∧ n < σ * (C+1) ^ A := by
  have hex : ∃ c : Nat, n < σ * c ^ A := by
    refine ⟨n+1,?_⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_self_pow hA.ne' _).trans
      (Nat.le_mul_of_pos_left _ hσ))
  have hh := Nat.find_spec hex
  have hgt : 1 < Nat.find hex := by
    by_contra! hn
    have hle := Nat.mul_le_mul_left σ (Nat.pow_le_pow_left hn A)
    rw [Nat.one_pow,Nat.mul_one] at hle
    omega
  refine ⟨Nat.find hex - 1,by omega,?_,?_⟩
  · exact Nat.le_of_not_lt (Nat.find_min hex (by omega))
  · rwa [Nat.sub_add_cancel (by omega)]

/-- Optimize the parameter bound without taking roots or assuming a
divisibility condition on n and the source count. -/
theorem optimize {n σ A K M : Nat} (hσ : 0 < σ) (hσn : σ ≤ n) (hA : 0 < A)
    (h : ∀ C : Nat, 0 < C → C * M ≤ K * (n + σ * C ^ A)) :
    M ^ A ≤ (4 * K) ^ A * n ^ (A-1) * σ := by
  obtain ⟨C,hC,hl,hu⟩ := choose_scale hσ hσn hA
  have hmul : (C+1) * M ≤ 4 * K * n := by
    calc
      _ ≤ 2 * C * M := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (C * M) := Nat.mul_assoc _ _ _
      _ ≤ 2 * (K * (n + σ * C ^ A)) := Nat.mul_le_mul_left _ (h C hC)
      _ ≤ 2 * (K * (2 * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [show 4 = 2 * 2 by decide]; ac_rfl
  apply Nat.le_of_mul_le_mul_left _ (hσ.trans_le hσn)
  calc
    n * M ^ A ≤ (σ * (C+1) ^ A) * M ^ A := Nat.mul_le_mul_right _ hu.le
    _ = σ * ((C+1) * M) ^ A := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ σ * (4 * K * n) ^ A := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmul _)
    _ = _ := by
      have hp : n ^ A = n ^ (A-1) * n := by
        rw [← Nat.pow_succ,show (A-1).succ = A by omega]
      rw [Nat.mul_pow (4*K),hp]
      ac_rfl

theorem preds_bound (hr : RPTS G f ρ) (hs : Stable G f ρ) (hc : FamilyConsistent G f ρ)
    (hi : SetIndexed G f ρ) (S : Finset V) (hS : S.Nonempty) (t : V) :
    (preds G ρ f S t).card ^ (2 ^ f) ≤
      (4 * factor f) ^ (2 ^ f) * Fintype.card V ^ (2 ^ f - 1) * S.card :=
  optimize (Finset.card_pos.mpr hS) (Finset.card_le_univ _) (Nat.pow_pos (by decide))
    (parametric hr hs hc hi S t)

/-- Exact, powered version of M ≤ 4·factor(f)·n^(2−1/A)·σ^(1/A). -/
def Size (f n σ M : Nat) : Prop :=
  M ^ (2 ^ f) ≤ (4 * factor f) ^ (2 ^ f) * n ^ (2 * 2 ^ f - 1) * σ

theorem Size.mono {n σ M M' : Nat} (h : Size f n σ M) (hle : M' ≤ M) :
    Size f n σ M' := (Nat.pow_le_pow_left hle _).trans h

variable [DecidableEq V]

theorem overlay_bound (hr : RPTS G f ρ) (hs : Stable G f ρ) (hc : FamilyConsistent G f ρ)
    (hi : SetIndexed G f ρ) (S : Finset V) :
    Size f (Fintype.card V) S.card (overlay G ρ f S).card := by
  unfold Size
  by_cases hS : S.Nonempty
  · obtain ⟨s,hsS⟩ := hS
    obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image
      (fun t => (preds G ρ f S t).card) ⟨s,Finset.mem_univ s⟩
    have hcount := overlay_count (G := G) (ρ := ρ) (f := f) (S := S)
      (k := (preds G ρ f S t).card) (fun x => ht x (Finset.mem_univ _))
    apply (Nat.pow_le_pow_left hcount _).trans
    rw [Nat.mul_pow]
    apply (Nat.mul_le_mul_left _ (preds_bound hr hs hc hi S ⟨s,hsS⟩ t)).trans
    have hh : 2 * 2 ^ f - 1 = 2 ^ f + (2 ^ f - 1) := by
      have := Nat.pow_pos (a := 2) (n := f) (by decide)
      omega
    rw [hh,Nat.pow_add]
    exact le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
  · have he : overlay G ρ f S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      rintro ⟨x,t⟩ hm
      obtain ⟨s,hs',_⟩ := mem_overlay.mp hm
      exact hS ⟨s,hs'⟩
    rw [he,Finset.card_empty,Nat.zero_pow (Nat.pow_pos (a := 2) (n := f) (by decide))]
    exact Nat.zero_le _

end Counting

/-- The actual set of unordered edges of a graph. -/
noncomputable def edges [DecidableEq V] (H : Graph V) : Finset (Sym2 V) := by
  classical
  exact (Finset.univ.filter (fun a : Arc V => H.adj a.1 a.2)).image undirected

theorem mem_edges [DecidableEq V] {H : Graph V} {x y : V} :
    s(x,y) ∈ edges H ↔ H.adj x y := by
  classical
  rw [edges,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,he⟩
    exact sameEdge_adj (a := a) (e := (x,y)) (undirected_eq.mp he) (Finset.mem_filter.mp ha).2
  · intro ha
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩

theorem graphOf_count [DecidableEq V] (A : Finset (Arc V)) :
    (edges (graphOf A)).card ≤ A.card := by
  classical
  have hsub : edges (graphOf A) ⊆ A.image undirected := by
    intro a ha
    induction a using Sym2.ind with
    | _ x y =>
      rcases (mem_edges.mp ha).2 with h | h
      · exact Finset.mem_image.mpr ⟨(x,y),h,rfl⟩
      · exact Finset.mem_image.mpr ⟨(y,x),h,undirected_eq.mpr (Or.inr rfl)⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem exists_indexed_family (G : Graph V) (f : Nat) :
    ∃ ρ, RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧
      Restorable G f ρ ∧ SetIndexed G f ρ := by
  obtain ⟨_,_,_,_,hall⟩ := theorem20 G finiteVertices
  obtain ⟨ρ,hρ⟩ := (hall f).generate
  obtain ⟨hr,hs,hc,ha⟩ := theorem19 (hall f) hρ
  exact ⟨ρ,hr,hs,hc,ha,hρ.setIndexed⟩

/-- Theorem 26, for an arbitrary consistent, stable, set-indexed family.
The cardinality counts actual undirected edges of the output subgraph. -/
theorem theorem26 [DecidableEq V] (hr : RPTS G f ρ) (hs : Stable G f ρ)
    (hc : FamilyConsistent G f ρ) (hi : SetIndexed G f ρ) (S : Finset V) :
    let H := graphOf (overlay G ρ f S)
    Preserver G H S Finset.univ f ∧
      Counting.Size f (Fintype.card V) S.card (edges H).card :=
  ⟨sourcewise hr hc S,(Counting.overlay_bound hr hs hc hi S).mono (graphOf_count _)⟩

/-- Theorem 31 (also Theorem 5). The preserver tolerates one more failure
than the sourcewise overlay used to build it. -/
theorem theorem31 [DecidableEq V] (G : Graph V) (S : Finset V) (f : Nat) :
    ∃ H, Preserver G H S S (f+1) ∧ Counting.Size f (Fintype.card V) S.card (edges H).card := by
  obtain ⟨ρ,hr,hs,hc,ha,hi⟩ := exists_indexed_family G (f+1)
  have hk := Nat.le_succ f
  exact ⟨_,theorem31_correct hr hc ha S,
    (theorem26 (hr.lower hk) (hs.lower hk) (hc.lower hk) (hi.lower hk) S).2⟩

namespace Label

open Counting Binary

/-- Exact, powered version of b ≤ 12·factor(f)·(⌊log₂ n⌋+1)·n^(2−1/A). -/
def BitBound (f n b : Nat) : Prop :=
  b ^ (2 ^ f) ≤ (12 * factor f * (n.log2 + 1)) ^ (2 ^ f) * n ^ (2 * 2 ^ f - 1)

theorem bit_bound {n : Nat} {G : Graph (Fin n)} {ρ : Family (Fin n)}
    (hr : RPTS G f ρ) (hs : Stable G f ρ) (hc : FamilyConsistent G f ρ)
    (hi : SetIndexed G f ρ) (s : Fin n) : BitBound f n (label G ρ f s).length := by
  have hsize := overlay_bound hr hs hc hi {s}
  unfold Size at hsize
  rw [Fintype.card_fin,Finset.card_singleton,Nat.mul_one] at hsize
  let m := (overlay G ρ f {s}).card
  have hmax : (max 1 m) ^ (2 ^ f) ≤
      (4 * factor f) ^ (2 ^ f) * n ^ (2 * 2 ^ f - 1) := by
    by_cases hm : 1 ≤ m
    · rw [max_eq_right hm]
      exact hsize
    · rw [max_eq_left (by omega : m ≤ 1),Nat.one_pow]
      have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
      exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide) (factor_pos f))) (Nat.pow_pos hn)
  unfold BitBound
  rw [label_length]
  have hlen : 1 + 2 * m ≤ 3 * max 1 m := by omega
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right (n.log2+1) hlen) (2 ^ f)).trans
  rw [Nat.mul_pow,Nat.mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax)).trans
  rw [show 12 = 3 * 4 by decide,Nat.mul_pow (3 * 4 * factor f),
      Nat.mul_assoc 3 4,Nat.mul_pow 3]
  exact le_of_eq (by simp only [Nat.mul_comm,Nat.mul_left_comm])

/-- Theorem 30 (also Theorem 10). Only the two binary labels, failed edge
IDs and public vertex universe are supplied to the executable decoder. -/
theorem theorem30 {n : Nat} (G : Graph (Fin n)) (f : Nat) :
    ∃ labels : Fin n → Bits, (∀ s, BitBound f n (labels s).length) ∧
      ∀ s t F, Valid G F → F.length ≤ f+1 →
        decode (labels s) (labels t) F = distance (G.without F) s t := by
  obtain ⟨ρ,hr,hs,hc,ha,hi⟩ := exists_indexed_family G (f+1)
  have hk := Nat.le_succ f
  exact ⟨label G ρ f,bit_bound (hr.lower hk) (hs.lower hk) (hc.lower hk) (hi.lower hk),
    fun s t _ hv hf => decode_correct hr hc ha s t hv hf⟩

end Label

end RestorableShortestPaths
