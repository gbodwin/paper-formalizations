import PathDiscrepancy.Keys

/-! The approved real-edge alternation for §§5.8–5.11. Sample one phase
per block and independent signs for all other edges on the same probability
space. Combine all contributions before applying the tail bound. -/
namespace PathDiscrepancy.Edges
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

theorem assemble (h : Cover P Y k C) (d : List V → Sym2 V → Bool)
    (coin : List V ⊕ Sym2 V → Bool) :
    ∃ c : Sym2 V → Bool,
      (∀ b ∈ C, ∀ x ∈ row b, sign (c x) = sign (d b x) * sign (coin (.inl b))) ∧
      (∀ x ∉ ground C, c x = coin (.inr x)) := by
  classical
  let owner := fun (x : Sym2 V) (hx : x ∈ ground C) => (mem_biUnion.mp hx).choose
  let c := fun x => if hx : x ∈ ground C then
      (if coin (.inl (owner x hx)) then d (owner x hx) x else !(d (owner x hx) x))
    else coin (.inr x)
  refine ⟨c, ?_, fun x hx => by simp [c,hx]⟩
  intro b hb x hx
  have mem : x ∈ ground C := mem_biUnion.mpr ⟨b,hb,hx⟩
  have ho : owner x mem = b := by
    have spec : owner x mem ∈ C ∧ x ∈ row (owner x mem) :=
      (mem_biUnion.mp mem).choose_spec
    by_contra ne
    exact disjoint_left.mp (separated h spec.1 hb ne) spec.2 hx
  simp only [c,mem,↓reduceDIte,ho]
  cases coin (.inl b) <;> cases d b x <;> decide

def terms (C : Finset (List V)) (R : Finset (Sym2 V)) (q : List V) :=
  C.disjSum ((R ∩ row q) \ ground C)

def weight (d : List V → Sym2 V → Bool) (R : Finset (Sym2 V)) (q : List V) :
    List V ⊕ Sym2 V → ℤ
  | .inl b => score (d b) (retain (row q) (retain R (edges b)))
  | .inr _ => 1

theorem expand (h : Cover P Y k C) (hc : Undirected P) (d : List V → Sym2 V → Bool)
    (coin : List V ⊕ Sym2 V → Bool) (R : Finset (Sym2 V)) :
    ∃ c : Sym2 V → Bool, ∀ q : List V, linearAnswer R (row q) c =
      signedSum (terms C R q) (weight d R q) coin := by
  obtain ⟨c,onBlock,off⟩ := assemble h d coin
  refine ⟨c,fun q => ?_⟩
  let F := fun b : List V => row q ∩ (R ∩ row b)
  have domain : R ∩ row q = C.biUnion F ∪ ((R ∩ row q) \ ground C) := by
    ext x
    have iff : x ∈ C.biUnion F ↔ x ∈ row q ∧ x ∈ R ∧ x ∈ ground C := by
      simp only [mem_biUnion,F,mem_inter,ground]
      grind
    rw [mem_union,iff,mem_sdiff,mem_inter]
    tauto
  have sep : Disjoint (C.biUnion F) ((R ∩ row q) \ ground C) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨b,hb,(mem_inter.mp (mem_inter.mp hx).2).2⟩)
  have pair : (C : Set (List V)).PairwiseDisjoint F := by
    intro b hb e he ne
    exact (separated h hb he ne).mono (inter_subset_right.trans inter_subset_right)
      (inter_subset_right.trans inter_subset_right)
  rw [linearAnswer_eq,domain,sum_union sep,sum_biUnion pair,signedSum,terms,sum_disjSum]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have nd : (retain (row q) (retain R (edges b))).Nodup :=
      ((simple (h.lengths hc.1 b hb).1).filter _).filter _
    change _ = score (d b) (retain (row q) (retain R (edges b))) * sign (coin (.inl b))
    rw [score,← List.sum_toFinset _ nd,retain_toFinset,retain_toFinset,sum_mul]
    exact sum_congr rfl fun x hx => onBlock b hb x (mem_inter.mp (mem_inter.mp hx).2).2
  · refine sum_congr rfl fun x hx => ?_
    simp [weight,off x (mem_sdiff.mp hx).2]

/-- Theorem 5.6 on unordered edge columns. A restriction can drop edges from
a block. Only the surviving real edges consume alternating phases. -/
theorem edge_five_six (tail : SignTail.{u}) (P : Finset (List V)) (hc : Undirected P)
    (U : Finset V) (sub : ∀ q ∈ P, q.toFinset ⊆ U)
    (k r : ℕ) (pos : 0 < k) (size : U.card ≤ k*k) (enough : 2*P.card < 2^r) :
    ∀ R ⊆ ground P, ∃ c : Sym2 V → Bool, ∀ q ∈ P,
      (linearAnswer R (row q) c).natAbs^2 ≤ 8*k*r := by
  classical
  intro R real
  obtain ⟨C,h,budget⟩ := prefix_cover hc U k pos
  have cap : C.card ≤ k := Nat.le_of_mul_le_mul_right (h.count.trans size) pos
  have alt : ∀ b ∈ C, ∃ c : Sym2 V → Bool, alternating c (retain R (edges b)) :=
    fun b hb => hasAlternation _ ((simple (h.lengths hc.1 b hb).1).filter _)
  choose! d hd using alt
  have incl : ∀ q ∈ P, terms C R q ⊆ C.disjSum R :=
    fun _ _ => disjSum_mono Subset.rfl (sdiff_subset.trans inter_subset_left)
  have bound : ∀ q ∈ P, ∀ x ∈ terms C R q, |weight d R q x| ≤ 1 := by
    intro q hq x hx
    cases x with
    | inl b =>
      have hb : b ∈ C := by simpa [terms] using hx
      have seg := bundle_interval hc R real b q (h.lengths hc.1 _ hb).1 hq
        (h.segment hc.1 _ hb _ hq)
      exact (alternatingBound _ _ (List.IsChain.infix (hd b hb) seg)).1
    | inr x => simp [weight]
  obtain ⟨coin,good⟩ := simultaneous tail _ P _ _ incl bound r enough
  obtain ⟨c,hc'⟩ := expand h hc d coin R
  refine ⟨c,fun q hq => ?_⟩
  rw [hc']
  apply (good q hq).trans
  apply Nat.mul_le_mul_right
  rw [terms,card_disjSum]
  have bd := (outside h hc hq (sub _ hq)).trans (budget q hq)
  have small : ((R ∩ row q) \ ground C).card ≤ (row q \ ground C).card :=
    card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
  omega

end PathDiscrepancy.Edges
