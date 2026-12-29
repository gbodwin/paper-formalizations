import IdDistance
namespace LightEFTSpanners.NativeWeighted.Layers.Rows
open Finset Raw
open scoped NNReal
variable {n m q b : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A B C : Ids m}

def backups (d : Rows n m) (B : Ids m) (e : Fin m) :=
  (B.erase e).filter fun j => d.key j = d.key e ∧ d.cost j ≤ d.cost e

def clipList (d : Rows n m) (q : ℕ) (A : Ids m) : List (Fin m) → Ids m :=
  List.rec A (fun e _ B =>
    if e ∈ B ∧ q < (d.backups B e).card then B.erase e else B)

theorem clipList_cons (d : Rows n m) (q : ℕ) (A : Ids m) (e : Fin m) (es : List (Fin m)) :
    d.clipList q A (e::es) =
    let B := d.clipList q A es
    if e ∈ B ∧ q < (d.backups B e).card then B.erase e else B := rfl

def clipped (d : Rows n m) (A : Ids m) (q : ℕ) := d.clipList q A (List.finRange m)

def Reduction (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (A B : Ids m) (q : ℕ) :=
  IsEFTSpanner G w A B q 1 ∧ minimumPreserverWeight G w B q = minimumPreserverWeight G w A q

theorem backups_mono (d : Rows n m) {e : Fin m} (h : B ⊆ C) :
    d.backups B e ⊆ d.backups C e := filter_subset_filter _ (erase_subset_erase _ h)

theorem clipList_spec (hd : Represents d G w A b) (q : ℕ) (es : List (Fin m)) :
    let B := d.clipList q A es
    Reduction G w A B q ∧ ∀ e ∈ es, e ∈ B → (d.backups B e).card ≤ q := by
  induction es with
  | nil => exact ⟨⟨⟨Subset.rfl,fun _ _ _ _ p => ⟨p,le_mul_of_one_le_left zero_le le_rfl⟩⟩,rfl⟩,by simp⟩
  | cons e es ih =>
    let B := d.clipList q A es
    obtain ⟨⟨hs,hm⟩,hu⟩ := ih
    have hb : B ⊆ A := hs.1
    simp only [clipList_cons]
    split
    · rename_i hc
      have hsp : Clip.Spare G w B q e (d.backups B e) := by
        refine ⟨filter_subset _ _,hc.2,?_⟩
        intro j hj
        obtain ⟨hmem,heq,hcost⟩ := mem_filter.mp hj
        have hja := hb (mem_erase.mp hmem).2
        have he : e ∈ A := hb hc.1
        have hle : (d.cost j:ℝ) ≤ d.cost e := by exact_mod_cast hcost
        rw [hd.weight _ hja,hd.weight _ he] at hle
        refine ⟨by exact_mod_cast hle,?_⟩
        intro u v l
        exact (hd.link j hja).isLink_iff_sym2_eq.mpr (heq.trans
            ((hd.link e he).isLink_iff_sym2_eq.mp l))

      refine ⟨⟨Clip.lift hs le_rfl (Clip.drop hsp),(Clip.drop_min hsp).trans hm⟩,?_⟩
      intro j hj hj'
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (notMem_erase _ _ hj').elim
      · exact (card_le_card (backups_mono d (erase_subset _ _))).trans
          (hu j hj (mem_erase.mp hj').2)
    · rename_i hc
      refine ⟨⟨hs,hm⟩,?_⟩
      intro j hj hj'
      rcases List.mem_cons.mp hj with rfl|hj
      · exact le_of_not_gt (fun h => hc ⟨hj',h⟩)
      · exact hu j hj hj'

theorem clipped_spec (hd : Represents d G w A b) (q : ℕ) :
    let B := d.clipped A q
    Reduction G w A B q ∧
    ∀ u v : Fin n, ∀ S ⊆ B, (∀ e ∈ S, G.IsLink e u v) → S.card ≤ q+1 := by
  obtain ⟨h,hb⟩ := clipList_spec hd q (List.finRange m)
  refine ⟨h,?_⟩
  intro u v S hs hlinks
  by_contra! hc
  obtain ⟨e,he,hmax⟩ := S.exists_max_image d.cost (card_pos.mp (by omega))
  have hk (j) (hj : j ∈ S) : d.key j = s(u,v) :=
    (hd.link j (h.1.1 (hs hj))).isLink_iff_sym2_eq.mp (hlinks j hj)
  have hsub : S.erase e ⊆ d.backups (d.clipped A q) e := by
    intro j hj
    have hm := (mem_erase.mp hj).2
    exact mem_filter.mpr ⟨erase_subset_erase _ hs hj,(hk j hm).trans (hk e he).symm,hmax _ hm⟩
  have := (card_le_card hsub).trans (hb e (by simp) (hs he))
  have := card_erase_add_one he
  omega
end LightEFTSpanners.NativeWeighted.Layers.Rows
