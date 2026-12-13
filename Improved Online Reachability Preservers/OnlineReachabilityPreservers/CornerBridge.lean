import OnlineReachabilityPreservers.CornerSelect

/-! A bridge can be rooted at either end of its river, or at the
adjacent incidence on the competing chain. Retain the original
path labels and vertex labels when taking subsets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p d k B : ℕ} {rows : Family n p}

abbrev Point (n p : ℕ) := Fin p × Fin n

inductive Role where
  | sourceRiver | targetRiver | firstArc | lastArc

def root (j : Role) (b : Bridge (Before rows) d) : Point n p :=
  match j with
  | .sourceRiver => (b.river,b.vertex 0)
  | .targetRiver => (b.river,b.vertex (Fin.last (d+1)))
  | .firstArc => (b.arc 0,b.vertex 0)
  | .lastArc => (b.arc (Fin.last d),b.vertex (Fin.last (d+1)))

def InSet (S : Finset (Point n p)) (b : Bridge (Before rows) d) : Prop :=
  (b.river,b.vertex 0) ∈ S ∧ (b.river,b.vertex (Fin.last (d+1))) ∈ S ∧
  ∀ i, (b.arc i,b.vertex i.castSucc) ∈ S ∧ (b.arc i,b.vertex i.succ) ∈ S

theorem InSet.has {S : Finset (Point n p)} {b : Bridge (Before rows) d}
    (ok : InSet S b) (j : Role) : root j b ∈ S := by
  cases j with
  | sourceRiver => exact ok.1
  | targetRiver => exact ok.2.1
  | firstArc => exact (ok.2.2 0).1
  | lastArc => exact (ok.2.2 (Fin.last d)).2

theorem InSet.mono {S T : Finset (Point n p)} {b : Bridge (Before rows) d}
    (ok : InSet T b) (sub : T ⊆ S) : InSet S b :=
  ⟨sub ok.1,sub ok.2.1,fun i => ⟨sub (ok.2.2 i).1,sub (ok.2.2 i).2⟩⟩

def labels (b : Bridge (Before rows) d) : Finset (Fin p) :=
  insert b.river (univ.image b.arc)

def vertices (b : Bridge (Before rows) d) : Finset (Fin n) := univ.image b.vertex

theorem sizes (b : Bridge (Before rows) d) (limit : d+2 ≤ k) :
    (labels b).card ≤ k ∧ (vertices b).card ≤ k := by
  constructor
  · exact (card_insert_le ..).trans ((Nat.add_le_add_right card_image_le 1).trans
      (by simpa [Nat.add_assoc] using limit))
  · exact card_image_le.trans (by simpa using limit)

theorem InSet.support {S : Finset (Point n p)} {b : Bridge (Before rows) d}
    (ok : InSet S b) : labels b ⊆ S.image Prod.fst ∧ vertices b ⊆ S.image Prod.snd := by
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact mem_image_of_mem Prod.fst ok.1
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem Prod.fst (ok.2.2 j).1
  · intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    refine Fin.cases ?_ (fun i => ?_) j
    · exact mem_image_of_mem Prod.snd ok.1
    · exact mem_image_of_mem Prod.snd (ok.2.2 i).2

/-- Every incidence subset larger than the indexed full maximum
contains a whole bridge on the original path and vertex labels. -/
theorem find (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    {S : Finset (Point n p)} (sub : S ⊆ pieceIncidences rows univ) (many : B < S.card) :
    ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, InSet S b := by
  let part := erasePieceIncidences rows (pieceIncidences rows univ \ S)
  have little (i) : (part i).Sublist (rows i) := erasePieceIncidences_sublist ..
  have nd (i) := (little i).nodup (ss i)
  have eq : pieceIncidences part univ = S := by
    unfold part
    rw [pieceIncidences_erase,sdiff_sdiff_right_self]
    exact inter_eq_right.mpr sub
  have on {i v} (h : v ∈ part i) : (i,v) ∈ S := by
    rw [← eq]
    exact mem_pieceIncidences.mpr ⟨mem_univ _,h⟩
  by_contra! no
  have free : BridgeFree (Before part) k := by
    intro d lim
    constructor
    intro b
    let c : Bridge (Before rows) d := b.mapPaths id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (ss i) (little i) step)
    exact no d lim c ⟨on b.riverStep.1,on b.riverStep.2.1,fun i =>
      ⟨on (b.arcStep i).1,on (b.arcStep i).2.1⟩⟩
  exact many.not_ge ((congrArg Finset.card eq.symm).trans (pieceIncidences_card nd univ) |>.le.trans (full.2 part nd free))

end OnlineReachabilityPreservers.Comparison.Corner
