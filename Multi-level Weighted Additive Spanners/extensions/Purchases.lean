import Corridor
namespace Layer
open MLWAS Finset
open scoped Classical
noncomputable section
variable {l : ℕ}

variable {H : Edges (V l)}

theorem short_arc {x y : V l} {d : ℕ} (lo : level x = 0) (ne : x ≠ y)
    (w : Walk (graph l) H x y d) (small : d < 2*l) : s(x,y) ∈ H := by
  cases w with
  | nil => contradiction
  | @cons x z y d e r =>
    have a : l ≤ (graph l).w s(x,z) := by
      rw [valueW,thick,ite_eq_left (by omega)]; exact le_max_left ..
    have b := lipschitz (Walk.edge (G := graph l) e)
    cases r with
    | nil => exact e
    | @cons z t y k _ _ =>
      have c : l ≤ (graph l).w s(z,t) := by
        rw [valueW,thick,ite_eq_left (by omega)]; exact le_max_left ..
      omega

def counter (j : J l) : C l := .inr (.inr (.inl j.2.1))

def clean (H : Edges (V l)) (j : J l) :=
  ∀ a, s(src j.1,port j.2.1 a) ∈ H → time j < level (port j.2.1 a)

theorem one_value {U : Type} {G : Graph U} {x y : U} {d : ℕ} {A : Family U} {H F : Edges U} {C : Finset U} (h : Gain G H F x y d C) (c : C ∈ A) : 1 ≤ (value G A H F x y d).card :=
  card_pos.mpr ⟨(x,C),mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self ..,c⟩,Or.inl ⟨rfl,h⟩⟩⟩

theorem accept (j : J l) (clear : clean H j) :
    buy (graph l) (family l) H (path j) (src j.1) (finish j) (4*l) = H ∪ path j := by
  have t : time j < 2*l := by unfold time; omega
  have missing : ¬ Near (graph l) H (src j.1) (block (counter j)) (time j) := by
    rintro ⟨v,m,k,w,le⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    have b := short_arc (H := H) rfl (by simp [src,counter]) w (le.trans_lt t)
    have low := clear a b
    have high := lipschitz w
    change level (port j.2.1 a) ≤ 0+k at high
    omega
  have p : Walk (graph l) (path j) (src j.1) (entry j) (time j) := by
    rw [← (front j).2.1]; exact Walk.edge (mem_insert_self ..)
  have gain : Gain (graph l) H (path j) (src j.1) (finish j) (4*l) (block (counter j)) :=
    ⟨entry j,mem_image.mpr ⟨slot j,mem_univ _,rfl⟩,_,_,p,(spec j).2.2.2,by omega,missing⟩
  have positive : 1 ≤ (value (graph l) (family l) H (path j) (src j.1) (finish j) (4*l)).card :=
    one_value gain (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  have c : (path j).card ≤ l+2 := by
    have h : ((range l).image (arc j)).card ≤ l := card_image_le.trans (card_range _).le
    exact (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (Nat.add_le_add_right h 1)) 1)
  apply ite_eq_left
  have a := Nat.mul_le_mul_right (2*(graph l).W+1) positive
  rw [one_mul] at a
  apply (card_le_card sdiff_subset).trans (c.trans (le_trans _ a))
  change l+2 ≤ 2*(2*l)+1
  omega

def pair (j : J l) := (src j.1,finish j)

theorem distinct : Function.Injective (pair (l := l)) := by
  rintro ⟨x,p,r⟩ ⟨y,q,s⟩ h
  simp [pair,src,finish,dst,slot] at h
  exact Prod.ext (Prod.ext h.1.1 h.1.2) (Prod.ext h.2.1 (Fin.ext h.2.2))

inductive Sequence (l : ℕ) : Edges (V l) → Finset (J l) → Edges (V l) → Prop
  | stop (H : Edges (V l)) : Sequence l H ∅ H
  | take {H K : Edges (V l)} {A : Finset (J l)} {j : J l} :
    j ∉ A → (∀ i ∈ A, time i ≤ time j) →
    Sequence l (buy (graph l) (family l) H (path j) (src j.1) (finish j) (4*l)) A K →
    Sequence l H (insert j A) K

theorem build (A : Finset (J l)) (fresh : ∀ j ∈ A, clean H j) :
    ∃ K, Sequence l H A K ∧ (∀ j ∈ A, path j ⊆ K) ∧ H ⊆ K := by
  induction A using Finset.strongInductionOn generalizing H with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|ne
    · subst A; exact ⟨_,.stop H,by simp,Subset.rfl⟩
    obtain ⟨j,hj,big⟩ := exists_max_image A time ne
    have ready : ∀ i ∈ A.erase j, clean (H ∪ path j) i := by
      intro i mi a m
      obtain ⟨ne,hi⟩ := mem_erase.mp mi
      rcases mem_union.mp m with h|h
      · exact fresh i hi a h
      obtain ⟨x,p,rfl⟩ := no_cross j i.1 i.2.1 a h
      have lt : time i < time j := by
        apply lt_of_le_of_ne (big i hi)
        intro eq
        unfold time at eq
        exact ne (Prod.ext x (Prod.ext p (Fin.ext (Nat.add_left_cancel eq))))
      rw [p]; exact lt.trans_eq (entry_level j).symm
    obtain ⟨K,seq,sub,inc⟩ := ih _ (erase_ssubset hj) ready
    refine ⟨K,?_,?_,subset_union_left.trans inc⟩
    · have u : Sequence l H (insert j (A.erase j)) K := by
        apply Sequence.take (notMem_erase _ _) (fun i h => big i (mem_of_mem_erase h))
        rw [accept j (fresh j hj)]; exact seq
      rwa [insert_erase hj] at u
    · intro i hi
      by_cases e : i = j
      · subst i; exact subset_union_right.trans inc
      exact sub i (mem_erase.mpr ⟨e,hi⟩)

end
end Layer

