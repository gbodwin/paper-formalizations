import SparseV1.Strip
import SparseV1.SubsetPlusTwoFold

namespace SparseV1
open Finset SimpleGraph SlackSparsification.SubsetPlusTwo
attribute [local instance] Classical.propDecidable
variable {V : Type*} {G H K : SimpleGraph V} {f : ℕ → V} {a b L : ℕ}

theorem route_with_cost {W : ℕ} [DecidableEq V] (t : Track G H f a b) (hab : a ≤ b)
    (mult : ∀ x y, G.Adj x y → K.edist x y ≤ L)
    (D : Family V)
    (cover : ∀ i ∈ Ico a b, ¬K.Adj (f i) (f (i+1)) → ∃ c ∈ D, f i ∈ c)
    (short : ∀ c ∈ D, ∀ x ∈ c, ∀ y ∈ c, K.edist x y ≤ G.edist x y + ↑W) :
    K.edist (f a) (f b) ≤ ↑(b-a + (L+W)*D.card) := by
  induction h : b-a using Nat.strong_induction_on generalizing a D with
  | h n ih =>
    by_cases he : a = b
    · subst a; simp
    by_cases ha : K.Adj (f a) (f (a+1))
    · have h' := ih (b-(a+1)) (by omega) (t.sub (Nat.le_succ _) le_rfl) (by omega) D
        (fun i hi => cover i (Ico_subset_Ico (Nat.le_succ _) le_rfl hi)) short rfl
      apply (K.edist_triangle (v := f (a+1))).trans
      apply (add_le_add (edist_eq_one_iff_adj.mpr ha).le h').trans
      exact_mod_cast (show 1 + (b-(a+1)+(L+W)*D.card) ≤ n+(L+W)*D.card by omega)
    obtain ⟨c,hc,hx⟩ := cover a (mem_Ico.mpr ⟨le_rfl,by omega⟩) ha
    let I := (Ico a b).filter fun i => f i ∈ c
    have hn : I.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,hx⟩⟩
    let j := I.max' hn
    obtain ⟨hj,hy⟩ := mem_filter.mp (I.max'_mem hn)
    obtain ⟨haj,hjb⟩ := mem_Ico.mp hj
    change a ≤ j at haj
    change j < b at hjb
    have h' := ih (b-(j+1)) (by omega) (t.sub (show a ≤ j+1 by omega) le_rfl) hjb (D.erase c)
      (by
        intro i hi hmi
        have hi' := Ico_subset_Ico (show a ≤ j+1 by omega) le_rfl hi
        obtain ⟨u,hu,hv⟩ := cover i hi' hmi
        refine ⟨u,mem_erase.mpr ⟨?_,hu⟩,hv⟩
        rintro rfl
        exact (not_lt_of_ge (I.le_max' i (mem_filter.mpr ⟨hi',hv⟩))) (mem_Ico.mp hi).1)
      (fun u hu => short u (mem_erase.mp hu).2) rfl
    have h1 := short c hc _ hx _ hy
    rw [t.metric a j le_rfl haj hjb.le] at h1
    have h2 := mult _ _ (t.step haj hjb)
    apply (K.edist_triangle (v := f j)).trans
    apply (add_le_add h1 ((K.edist_triangle (v := f (j+1))).trans (add_le_add h2 h'))).trans
    norm_cast
    rw [← card_erase_add_one hc,mul_add,mul_one]
    omega

theorem route [DecidableEq V] (t : Track G H f a b) (hab : a ≤ b)
    (mult : ∀ x y, G.Adj x y → K.edist x y ≤ L)
    (D : Family V)
    (cover : ∀ i ∈ Ico a b, ¬K.Adj (f i) (f (i+1)) → ∃ c ∈ D, f i ∈ c)
    (short : ∀ c ∈ D, ∀ x ∈ c, ∀ y ∈ c, K.edist x y ≤ G.edist x y + 8) :
    K.edist (f a) (f b) ≤ ↑(b-a + (L+8)*D.card) := by
  apply route_with_cost (W := 8) t hab mult D cover
  simpa using short

variable [DecidableEq V]
noncomputable def fat (C : Family V) (P : Finset V) := P ∪ area (meet C P)
noncomputable def near (C S : Family V) (A : Finset V) :=
  S.filter fun P => ∃ x ∈ fat C P, x ∈ A

variable [Fintype V] {e d m : ℕ} {S : Family V}

theorem anchor (B : ClusteringCertificate G e) {P : Finset V} {x : V}
    (h : x ∈ fat B.clusters P) : ∃ y ∈ P, B.base.edist x y ≤ 2 := by
  rcases mem_union.mp h with hx|hx
  · exact ⟨x,hx,by simp⟩
  obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hC,y,hy,hp⟩ := mm.mp hc
  exact ⟨y,hp,B.diameter c hC x hx y hy⟩

theorem route_cost (B : ClusteringCertificate G e)
    (h : Strips G B.clusters d m H S) (t : Track G H f a b) (hab : a ≤ b)
    (hB : B.base ≤ K) (hH : H ≤ K) (mult : ∀ x y, G.Adj x y → K.edist x y ≤ L) :
    K.edist (f a) (f b) ≤ ↑(b-a + (L+8)*
      ((meet (clean B.clusters S) (seg f a b)).card + (near B.clusters S (seg f a b)).card)) := by
  let D := meet (clean B.clusters S) (seg f a b)
  let T := near B.clusters S (seg f a b)
  let A := D ∪ T.image (fat B.clusters)
  have hc : A.card ≤ D.card + T.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  refine le_trans (route t hab mult A ?_ ?_)
    (ENat.natCast_le_natCast.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))
  · intro i hi hmiss
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have hv : f i ∈ seg f a b := mem_image_of_mem _ (mem_Icc.mpr ⟨ha,hb.le⟩)
    obtain ⟨c,hc,_,_,hx,_⟩ := B.missing _ _ (t.step ha hb) (fun ha => hmiss (hB ha))
    by_cases hd : c ∈ meet B.clusters (area S)
    · obtain ⟨_,y,hy,hys⟩ := mm.mp hd
      obtain ⟨P,hP,hyp⟩ := mem_biUnion.mp hys
      have hiP : f i ∈ fat B.clusters P :=
        mem_union_right _ (mem_biUnion.mpr ⟨c,mm.mpr ⟨hc,y,hy,hyp⟩,hx⟩)
      exact ⟨_,mem_union_right _ (mem_image_of_mem _ (show P ∈ T from
        mem_filter.mpr ⟨hP,_,hiP,hv⟩)),hiP⟩
    exact ⟨_,mem_union_left _ (mm.mpr ⟨mem_sdiff.mpr ⟨hc,hd⟩,_,hx,hv⟩),hx⟩
  intro c hc x hx y hy
  rcases mem_union.mp hc with hd|hp
  · have hh := B.diameter c (mem_sdiff.mp (mm.mp hd).1).1 x hx y hy
    exact ((edist_anti hB).trans hh).trans
      ((show (2 : ℕ∞) ≤ 8 by norm_num).trans (le_add_self))
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
  obtain ⟨u,hu,hxu⟩ := anchor B hx
  obtain ⟨v,hv,hyv⟩ := anchor B hy
  have huv := (h.exactOn P (mem_filter.mp hP).1 u hu v hv).1
  have hux : G.edist u x ≤ 2 := by rw [edist_comm]; exact (edist_anti B.base_le).trans hxu
  have hvy : K.edist v y ≤ 2 := by rw [edist_comm]; exact (edist_anti hB).trans hyv
  have hg := (G.edist_triangle (u := u) (v := x) (w := v)).trans
    (add_le_add hux ((G.edist_triangle (v := y)).trans
      (add_le_add le_rfl ((edist_anti B.base_le).trans hyv))))
  apply (K.edist_triangle (v := u)).trans
  apply (add_le_add ((edist_anti hB).trans hxu) ((K.edist_triangle (v := v)).trans
    (add_le_add (((edist_anti hH).trans huv).trans hg) hvy))).trans
  rw [show (8 : ℕ∞) = 2+2+2+2 by norm_num]
  exact le_of_eq (by ac_rfl)

end SparseV1
