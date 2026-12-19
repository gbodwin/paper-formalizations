import OnlineReachabilityPreservers.ReefAvoidance

/-! The two coordinates of a support record the paths and vertices
used by an answer, after omitting the given incidence's two labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}

variable {R : Mask n p} {r : ℕ}

def Supports (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (e : Point n p) (R : Mask n p) :=
  ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, InSet S b ∧ Uses e b ∧ key e b = R

theorem shape (h : Supports rows k S e R) :
    Away e R ∧ R.1.card ≤ k-1 ∧ R.2.card ≤ k-1 ∧ 0 < R.1.card := by
  obtain ⟨d,lim,b,_,use,rfl⟩ := h
  have off : b.river ∉ univ.image b.arc := by
    rintro m
    obtain ⟨i,_,eq⟩ := mem_image.mp m
    exact b.river_ne_arc i eq.symm
  refine ⟨by simp [Away,key],?_⟩
  simp only [key,card_erase_of_mem use.both.1,card_erase_of_mem use.both.2]
  rw [labels,vertices,card_insert_of_notMem off,card_image_of_injective _ b.distinctArcs,
    card_image_of_injective _ b.distinctVertices]
  simp only [card_univ,Fintype.card_fin]
  omega

def Pack (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (e : Point n p) (r : ℕ) :=
  ∃ A : Finset (Mask n p), A.card = r ∧ (∀ R ∈ A, Supports rows k S e R) ∧
    ∀ R ∈ A, ∀ U ∈ A, R ≠ U → Clear R U

theorem packing [NeZero q] (st : Stable rows k q S) (on : e ∈ S)
    (budget : 4*(r-1)*(k-1) ≤ q) : Pack rows k S e r := by
  induction r with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨A,sz,wit,dis⟩ := ih (le_trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) budget)
    let D : Mask n p := (A.biUnion Prod.fst,A.biUnion Prod.snd)
    have away : Away e D := by
      constructor
      · intro h
        obtain ⟨R,m,hit⟩ := mem_biUnion.mp h
        exact (shape (wit R m)).1.1 hit
      · intro h
        obtain ⟨R,m,hit⟩ := mem_biUnion.mp h
        exact (shape (wit R m)).1.2 hit
    have few : 2*width D ≤ q := by
      have a := card_biUnion_le_card_mul A Prod.fst (k-1) (fun R h => (shape (wit R h)).2.1)
      have b := card_biUnion_le_card_mul A Prod.snd (k-1) (fun R h => (shape (wit R h)).2.2.1)
      rw [sz] at a b
      rw [Nat.add_sub_cancel,mul_assoc] at budget
      simp only [width,D]
      omega
    obtain ⟨d,lim,b,ok,use,avoids⟩ := escape st on away few
    let W := key e b
    have fresh : Supports rows k S e W := ⟨d,lim,b,ok,use,rfl⟩
    have separate (U) (h : U ∈ A) : Clear U W := by
      have a : U.1 ⊆ D.1 := fun _ m => mem_biUnion.mpr ⟨U,h,m⟩
      have c : U.2 ⊆ D.2 := fun _ m => mem_biUnion.mpr ⟨U,h,m⟩
      exact ⟨avoids.1.mono (erase_subset ..) a,avoids.2.mono (erase_subset ..) c⟩
    have new : W ∉ A := by
      intro m
      obtain ⟨i,hi⟩ := card_pos.mp (shape fresh).2.2.2
      exact disjoint_left.mp (separate W m).1 hi hi
    refine ⟨insert W A,by rw [card_insert_of_notMem new,sz],?_,?_⟩
    · exact fun U h => (mem_insert.mp h).elim (fun eq => eq.symm ▸ fresh) (wit U)
    intro U h V j ne
    rcases mem_insert.mp h with rfl|h <;> rcases mem_insert.mp j with rfl|j
    · exact (ne rfl).elim
    · exact ⟨(separate V j).1.symm,(separate V j).2.symm⟩
    · exact separate U h
    · exact dis U h V j ne

end OnlineReachabilityPreservers.Comparison.Reef
