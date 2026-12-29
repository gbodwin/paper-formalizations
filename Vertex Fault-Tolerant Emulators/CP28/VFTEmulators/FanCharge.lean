import VFTEmulators.FanChoice
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def cut (m p : ℕ) : Finset (N m p) := {w,z,v}
def K (p : ℕ) : Graph (N m p) := (input J p).filter fun e => ∀ b ∈ cut m p, b ∉ e
def Far (p : ℕ) := ∀ ij ∈ J,
  5 < dist ((K J p).erase s(a ij.1,y ij.2)) unitW ∅ (a ij.1) (y ij.2)
def Cap (h : ℕ) := (∀ i, (J.filter (fun b => b.1 = i)).card ≤ h) ∧
  (∀ i, (J.filter (fun b => b.2 = i)).card ≤ h)
theorem retain (i j : N m p) (hi : i ∉ cut m p) (hj : j ∉ cut m p)
    (adj : Adj (input J p) i j) : Adj (K J p) i j := by
  refine ⟨adj.1,mem_filter.mpr ⟨adj.2,?_⟩⟩
  intro b hb h
  rcases Sym2.mem_iff.mp h with rfl|rfl <;> contradiction
theorem skipped (far : Far J p) (i j : Fin m) (e : (i,j) ∈ J)
    (miss : s(a i,y j) ∉ span J R) :
    s(a i,y j) ∈ FilterFan.paid (K J p) (R.image link) := by
  refine pay_one (H := H J R s(a i,y j)) (retain J) (cheap J) ?_ (far (i,j) e) ?_
  · intro b c hb hc h
    rcases mem_union.mp h.2 with g|g
    · obtain ⟨q,lt⟩ := (prior_mem J R).mp g
      exact .inl (mem_erase.mpr ⟨fun eq => lt.ne (congrArg _ eq),
        (retain J b c hb hc ⟨h.1,((rule J R _).mp q).1⟩).2⟩)
    obtain ⟨q,mq,eq⟩ := mem_image.mp g
    exact .inr (mem_image.mpr ⟨q,(mem_filter.mp mq).1,eq⟩)
  by_contra! big
  apply miss
  refine (accept J R _ _).mpr ⟨by simp [tag,e],cut m p,by simp [cut],by simp [cut],
    by simp [cut],?_⟩
  simpa [costW,tag,e] using big
def dirty := R.biUnion fun q => ({q.1,q.2.1} : Finset _)
theorem leftClean {b : N m p} (g : b ∉ dirty R) : untouched R b := by
  intro q h e
  exact g (mem_biUnion.mpr ⟨q,h,by simpa [link,Sym2.mem_iff] using e⟩)
theorem smudge : (dirty R).card ≤ 2*R.card := by
  apply card_biUnion_le.trans
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => (card_insert_le ..).trans (by simp)
def rows : Finset (N m p) := (univ.image x) \ dirty R
def keep := J.filter fun ij => y ij.2 ∉ dirty R ∧ s(a ij.1,y ij.2) ∈ span J R
theorem lost (far : Far J p) {h : ℕ} (cap : Cap J h) :
    J.card ≤ (keep J R).card + 2*R.card*h + 5*R.card := by
  let L := (univ.filter fun j : Fin m => y j ∈ dirty R)
  let B := L.biUnion fun j => J.filter fun b => b.2 = j
  have sizeL : L.card ≤ 2*R.card :=
    (card_le_card_of_injOn y (fun _ g => (mem_filter.mp g).2) (fun _ _ _ _ => N.y.inj)).trans (smudge R)
  have sizeB : B.card ≤ 2*R.card*h := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (s := L) (fun j _ => cap.2 j)).trans (by simpa using Nat.mul_le_mul_right h sizeL)
  let C := J.filter fun ij => s(a ij.1,y ij.2) ∉ span J R
  have sizeC : C.card ≤ 5*R.card := by
    refine le_trans ?_ ((total_bill (K J p) (R.image link)).trans (Nat.mul_le_mul_left _ card_image_le))
    refine card_le_card_of_injOn (fun ij => s(a ij.1,y ij.2)) ?_ ?_
    · exact fun ij g => skipped J R far _ _ (mem_filter.mp g).1 (mem_filter.mp g).2
    rintro ⟨i,j⟩ _ ⟨b,c⟩ _ eq
    simpa [Sym2.eq_iff] using eq
  have sub : J ⊆ keep J R ∪ B ∪ C := by
    intro ij g
    by_cases miss : s(a ij.1,y ij.2) ∈ span J R
    · apply mem_union_left
      by_cases bad : y ij.2 ∈ dirty R
      · exact mem_union_right _ (mem_biUnion.mpr ⟨ij.2,mem_filter.mpr ⟨mem_univ _,bad⟩,
          mem_filter.mpr ⟨g,rfl⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨g,bad,miss⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,miss⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left sizeB _)) sizeC))

end
end VFTEmulators.Gadget
