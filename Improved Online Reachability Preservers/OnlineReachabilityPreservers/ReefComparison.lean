import OnlineReachabilityPreservers.ReefPacking
import OnlineReachabilityPreservers.ComparisonCriterion
import OnlineReachabilityPreservers.OppositeIntersectionPruning

/-! A restriction of the comparison problem in the printed Lemma 39.
The requested number of alternatives is fixed independently of both budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}

variable {r C : ℕ}

def LinearRows (rows : Family n p) :=
  ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y

def Robust (rows : Family n p) (k r : ℕ) :=
  ∀ e ∈ pieceIncidences rows univ, Pack rows k (pieceIncidences rows univ) e r

def colors (k r : ℕ) := 4*(r-1)*(k-1)+1

/-- Starting with arbitrary simple half-free paths, simultaneously enforce
linearity and the packing test, retaining the same cutoff. -/
theorem extract (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (three : 3 ≤ k) (full : FullMaximum n p k B) (r : ℕ) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧
      HalfBridgeFree (Before out) k ∧ LinearRows out ∧ Robust out k r ∧
      mass rows ≤ 2*(mass out + 2*colors k r*B) := by
  let mid := removeOppositeIntersections rows
  have sub i : (mid i).Sublist (rows i) := removeOppositeIntersections_sublist ..
  have nd i := (sub i).nodup (ss i)
  have cost : mass rows ≤ 2 * mass mid := removeOppositeIntersections_mass ss free three
  let : NeZero (colors k r) := ⟨by unfold colors;omega⟩
  obtain ⟨S,part,st,low⟩ := supply nd full (colors k r)
  obtain ⟨out,keep,_,size,ok⟩ := realize nd part st
  have sub' i := (keep i).trans (sub i)
  refine ⟨out,sub',?_,?_,?_,cost.trans (Nat.mul_le_mul_left 2 (size.symm ▸ low))⟩
  · intro d hd b early
    exact free hd (b.mapPaths id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (ss i) (sub' i) step)) early
  · intro i j x y ne xi xj yi yj
    exact removeOppositeIntersections_unique ss free (by omega) ne
      ((keep i).subset xi) ((keep j).subset xj) ((keep i).subset yi) ((keep j).subset yj)
  · exact fun e on => packing ok on (Nat.le_succ _)

def Test (k r C : ℕ) : Prop :=
  ∀ ⦃n p B : ℕ⦄, 0 < n → 0 < p → FullMaximum n p k B →
    ∀ rows : Family n p, (∀ i, (rows i).Nodup) → HalfBridgeFree (Before rows) k →
      LinearRows rows → Robust rows k r → mass rows ≤ C*B

theorem Test.ratio (test : Test k r C) (three : 3 ≤ k) :
    Ratio k (2*(C+2*colors k r)) := by
  intro n p B hn hp full rows ss free
  obtain ⟨out,part,ok,one,rich,pay⟩ := extract ss free three full r
  have bound := test hn hp full out (fun i => (part i).nodup (ss i)) ok one rich
  rw [mul_assoc,add_mul]
  exact pay.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right bound _))

/-- Equivalence at the output averages. Neither side is assumed true. -/
theorem printed_iff (three : 3 ≤ k) (r : ℕ) :
    (∃ C, Printed k C) ↔ ∃ C, Test k r C := by
  rw [printed_iff_ratio (by omega : 2 ≤ k)]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun _ _ _ hn hp full rows ss free _ _ => h hn hp full rows ss free⟩
  · rintro ⟨C,h⟩
    exact ⟨_,h.ratio three⟩

end OnlineReachabilityPreservers.Comparison.Reef
