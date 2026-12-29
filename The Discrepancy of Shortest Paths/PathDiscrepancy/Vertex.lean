import PathDiscrepancy.Cover
import PathDiscrepancy.Coins
import Mathlib.Data.Finset.Sum

/-! v4 Section 5.2. Constructive phase assembly and hereditary vertex bound. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]

theorem hasAlternation (b : List V) (h : b.Nodup) : ∃ c : V → Bool, alternating c b := by
  induction b with
  | nil => exact ⟨fun _ => true, .nil⟩
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    obtain ⟨c,hc⟩ := ih ht
    cases t with
    | nil => exact ⟨c, .singleton _⟩
    | cons y t =>
      let d := fun z => if z = x then !(c y) else c z
      have same : ∀ z ∈ y::t, d z = c z := by
        intro z hz
        have ne : z ≠ x := by rintro rfl; exact hx hz
        simp [d,ne]
      refine ⟨d, List.isChain_cons_cons.mpr ⟨?_, ?_⟩⟩
      · rw [same y (by simp)]
        simp [d]
      · apply List.IsChain.imp_of_mem_imp _ hc
        intro a b ha hb hab
        rw [same a ha, same b hb]
        exact hab

/-- Each selected vertex belongs to a single block or is independently colored. -/
theorem Cover.assemble {P C : Finset (List V)} {Y : Finset V} {k : ℕ}
    (h : Cover P Y k C) (d : List V → V → Bool)
    (coin : List V ⊕ V → Bool) :
    ∃ c : V → Bool,
      (∀ b ∈ C, ∀ x ∈ b.toFinset, sign (c x) = sign (d b x) * sign (coin (.inl b))) ∧
      (∀ x ∉ occupied C, c x = coin (.inr x)) := by
  classical
  let owner := fun (x : V) (hx : x ∈ occupied C) => (mem_biUnion.mp hx).choose
  let c := fun x => if hx : x ∈ occupied C then
      (if coin (.inl (owner x hx)) then d (owner x hx) x else !(d (owner x hx) x))
    else coin (.inr x)
  refine ⟨c, ?_, fun x hx => by simp [c,hx]⟩
  intro b hb x hx
  have mem : x ∈ occupied C := mem_biUnion.mpr ⟨b,hb,hx⟩
  have ho : owner x mem = b := by
    have spec : owner x mem ∈ C ∧ x ∈ (owner x mem).toFinset :=
      (mem_biUnion.mp mem).choose_spec
    by_contra ne
    exact disjoint_left.mp (h.disjoint spec.1 hb ne) spec.2 hx
  simp only [c, mem, ↓reduceDIte, ho]
  cases coin (.inl b) <;> cases d b x <;> decide

def blockTerms (C : Finset (List V)) (Y : Finset V) (p : List V) :=
  C.disjSum ((Y ∩ p.toFinset) \ occupied C)

def coeff (d : List V → V → Bool) (p : List V) : List V ⊕ V → ℤ
  | .inl b => score (d b) (retain p.toFinset b)
  | .inr _ => 1

theorem Cover.expand {P C : Finset (List V)} {Y : Finset V} {k : ℕ}
    (h : Cover P Y k C) (hc : Contiguous P) (d : List V → V → Bool)
    (coin : List V ⊕ V → Bool) :
    ∃ c : V → Bool, ∀ p : List V, linearAnswer Y p.toFinset c =
      signedSum (blockTerms C Y p) (coeff d p) coin := by
  obtain ⟨c, onBlock, outside⟩ := h.assemble d coin
  refine ⟨c, fun p => ?_⟩
  let F := fun b : List V => p.toFinset ∩ b.toFinset
  have domain : Y ∩ p.toFinset = C.biUnion F ∪ ((Y ∩ p.toFinset) \ occupied C) := by
    ext x
    have sx : x ∈ occupied C → x ∈ Y := fun e => h.inside e
    have iff : x ∈ C.biUnion F ↔ x ∈ p.toFinset ∧ x ∈ occupied C := by
      simp only [mem_biUnion, F, mem_inter, occupied]
      grind
    rw [mem_union, iff, mem_sdiff, mem_inter]
    tauto
  have sep : Disjoint (C.biUnion F) ((Y ∩ p.toFinset) \ occupied C) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨b,hb,(mem_inter.mp hx).2⟩)
  have pair : (C : Set (List V)).PairwiseDisjoint F := by
    intro b hb e he ne
    exact (h.disjoint hb he ne).mono inter_subset_right inter_subset_right
  rw [linearAnswer_eq, domain, sum_union sep, sum_biUnion pair, signedSum, blockTerms, sum_disjSum]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have nd : (retain p.toFinset b).Nodup := (h.lengths hc b hb).1.filter _
    change _ = score (d b) (retain p.toFinset b) * sign (coin (.inl b))
    rw [score, ← List.sum_toFinset _ nd, retain_toFinset, sum_mul]
    exact sum_congr rfl fun x hx => onBlock b hb x (mem_inter.mp hx).2
  · refine sum_congr rfl fun x hx => ?_
    simp [coeff, outside x (mem_sdiff.mp hx).2]

/-- Theorem 5.2, simultaneous over the paths for each restriction.
Choose k=ceil(sqrt n) and r of order log n for a polynomial number of paths. -/
theorem vertex_five_two (tail : SignTail.{u}) (P : Finset (List V)) (hc : Contiguous P)
    (U : Finset V) (k r : ℕ) (pos : 0 < k) (size : U.card ≤ k*k)
    (enough : 2*P.card < 2^r) :
    ∀ Y ⊆ U, ∃ c : V → Bool, ∀ p ∈ P,
      (linearAnswer Y p.toFinset c).natAbs^2 ≤ 4*k*r := by
  classical
  intro Y sub
  obtain ⟨C, h⟩ := greedy P Y k pos
  have cap : C.card ≤ k :=
    Nat.le_of_mul_le_mul_right (h.count.trans ((card_le_card sub).trans size)) pos
  have alt : ∀ b ∈ C, ∃ c : V → Bool, alternating c b :=
    fun b hb => hasAlternation b (h.lengths hc b hb).1
  choose! d hd using alt
  have incl : ∀ p ∈ P, blockTerms C Y p ⊆ C.disjSum Y :=
    fun _ _ => disjSum_mono Subset.rfl (sdiff_subset.trans inter_subset_left)
  have bound : ∀ p ∈ P, ∀ x ∈ blockTerms C Y p, |coeff d p x| ≤ 1 := by
    intro p hp x hx
    cases x with
    | inl b =>
      have hb : b ∈ C := by simpa [blockTerms] using hx
      exact (h.phase hc _ hb _ hp _ (hd _ hb)).1
    | inr x => simp [coeff]
  obtain ⟨coin, good⟩ := simultaneous tail _ P _ _ incl bound r enough
  obtain ⟨c, expand⟩ := h.expand hc d coin
  refine ⟨c, fun p hp => ?_⟩
  rw [expand]
  apply (good p hp).trans
  apply Nat.mul_le_mul_right
  rw [blockTerms, card_disjSum]
  have := h.remainder p hp
  omega

end PathDiscrepancy
