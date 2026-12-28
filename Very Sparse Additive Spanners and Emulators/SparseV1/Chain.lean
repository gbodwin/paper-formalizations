import SparseV1.Rail
namespace SparseV1.Rail
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {B q : ℕ} (hq : 5 ≤ q)

def X (i : Fin B) : V B q := (i,⟨0,by omega⟩)
def Y (i : Fin B) : V B q := (i,⟨1,by omega⟩)
def Z (i : Fin B) : V B q := (i,⟨2,by omega⟩)

theorem spoke (i : Fin B) (v : V B q) (hv : v.1 = i) (hn : role v ≠ 1) :
    (base B q).Adj (Y hq i) v :=
  Or.inl (Or.inl ⟨congrArg Fin.val hv.symm,rfl,hn⟩)

theorem diag (i j : Fin B) (h : i.val+1 = j.val) :
    (base B q).Adj (Y hq i) (X hq j) := Or.inl (Or.inr ⟨h,rfl,rfl⟩)

theorem spine (i j : Fin B) (h : i.val+1 = j.val) :
    (input B q).Adj (X hq i) (X hq j) := Or.inr (Or.inl ⟨h,by exact Nat.zero_le _,rfl⟩)

theorem detour {u v : V B q} (h : adj u v) (hn : ¬(base B q).Adj u v) :
    (role u = 0 ∧ role v = 0) ∧ (pos u + 1 = pos v ∨ pos v + 1 = pos u) := by
  change ¬(link u v ∨ link v u) at hn
  unfold adj at h
  unfold link at hn
  omega

include hq in
theorem mult {u v : V B q} (h : (input B q).Adj u v) :
    (base B q).edist u v ≤ 2 := by
  by_cases hn : (base B q).Adj u v
  · rw [edist_eq_one_iff_adj.mpr hn];norm_num
  obtain ⟨⟨hu,hv⟩,hs⟩ := detour h hn
  have aux (a b : V B q) (ha : role a = 0) (hb : role b = 0) (he : pos a+1 = pos b) :
      (base B q).edist a b ≤ 2 := by
    have h1 := (spoke hq a.1 a rfl (by omega)).symm
    have h2 : (base B q).Adj (Y hq a.1) b := Or.inl (Or.inr ⟨he,rfl,hb⟩)
    apply ((base B q).edist_triangle (v := Y hq a.1)).trans
    rw [edist_eq_one_iff_adj.mpr h1,edist_eq_one_iff_adj.mpr h2];norm_num
  rcases hs with hl|hr
  · exact aux u v hu hv hl
  rw [edist_comm];exact aux v u hv hu hr

def height (u : V B q) : ℕ := 2*pos u + if role u = 0 then 0 else 1

theorem lower {U : Type*} (G : SimpleGraph U) (w : U → ℕ)
    (lip : ∀ u v, G.Adj u v → w v ≤ w u + 1) (x y : U) :
    ↑(w y - w x) ≤ G.edist x y := by
  apply le_iInf
  intro p
  apply ENat.natCast_le_natCast.mpr
  suffices w y ≤ w x + p.length by omega
  induction p with
  | nil => simp
  | cons h p ih => rw [Walk.length_cons];have := lip _ _ h;omega

theorem lipG (u v : V B q) (h : (input B q).Adj u v) : pos v ≤ pos u+1 := by
  change adj u v at h
  unfold adj at h;omega

theorem lipH (u v : V B q) (h : (base B q).Adj u v) : height v ≤ height u+1 := by
  change link u v ∨ link v u at h
  unfold link at h
  unfold height;split_ifs <;> omega

theorem row (i j : Fin B) (hij : i.val ≤ j.val) :
    (input B q).edist (X hq i) (X hq j) = ↑(j.val-i.val) ∧
    (base B q).edist (X hq i) (X hq j) = ↑(2*(j.val-i.val)) := by
  have upper (n : ℕ) (hn : n < B) (h : i.val ≤ n) :
      (input B q).edist (X hq i) (X hq ⟨n,hn⟩) ≤ ↑(n-i.val) ∧
      (base B q).edist (X hq i) (X hq ⟨n,hn⟩) ≤ ↑(2*(n-i.val)) := by
    induction n,h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      let k : Fin B := ⟨n,by omega⟩
      obtain ⟨hg,hh⟩ := ih (by omega)
      have step := spine hq k ⟨n+1,hn⟩ rfl
      constructor
      · apply ((input B q).edist_triangle (v := X hq k)).trans
        apply (add_le_add hg (edist_eq_one_iff_adj.mpr step).le).trans
        norm_cast;omega
      apply ((base B q).edist_triangle (v := X hq k)).trans
      apply (add_le_add hh (mult hq step)).trans
      norm_cast;omega
  obtain ⟨hg,hh⟩ := upper _ j.isLt hij
  refine ⟨le_antisymm hg (lower _ pos lipG (X hq i) (X hq j)),le_antisymm hh ?_⟩
  apply le_trans _ (lower _ height lipH (X hq i) (X hq j))
  apply ENat.natCast_le_natCast.mpr
  simp [height,X,role,pos];omega

include hq in
theorem connected (u v : V B q) : (base B q).Reachable u v := by
  have toX (x : V B q) : (base B q).Reachable x (X hq x.1) := by
    have hr : (base B q).Reachable x (Y hq x.1) := by
      by_cases h : role x = 1
      · exact (show x = Y hq x.1 from ext rfl h).symm ▸ Reachable.refl _
      exact (spoke hq x.1 x rfl h).symm.reachable
    exact hr.trans (spoke hq x.1 (X hq x.1) rfl (by exact Nat.zero_ne_one)).reachable
  have go (i j : Fin B) (h : i.val ≤ j.val) :
      (base B q).Reachable (X hq i) (X hq j) :=
    reachable_of_edist_ne_top (by rw [(row hq i j h).2]; exact (ENat.natCast_lt_top _).ne)
  apply (toX u).trans
  apply Reachable.trans _ (toX v).symm
  rcases le_total u.1.val v.1.val with h|h
  · exact go _ _ h
  exact (go _ _ h).symm

include hq in
theorem size : (base B q).edgeFinset.card ≤ 2*Fintype.card (V B q) := by
  let F := fun v : V B q => s(Y hq v.1,v)
  let D := fun v : V B q => s(Y hq ⟨pos v-1,by have := v.1.isLt;unfold pos;omega⟩,v)
  have haux (u v : V B q) (h : link u v) :
      s(u,v) ∈ univ.image F ∪ univ.image D := by
    rcases h with ⟨hp,hr,_⟩|⟨hp,hr,_⟩
    · have he : u = Y hq v.1 := ext hp hr
      exact mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,by simp [F,he]⟩)
    have he : u = Y hq (B := B) ⟨pos v-1,by unfold pos;omega⟩ :=
      ext (show pos u = pos v-1 by omega) hr
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,by simp [D,he]⟩)
  have hs : (base B q).edgeFinset ⊆ univ.image F ∪ univ.image D := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have h : link u v ∨ link v u := mem_edgeFinset.mp he
      rcases h with h|h
      · exact haux _ _ h
      rw [Sym2.eq_swap];exact haux _ _ h
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (card_le_univ _)) (card_image_le.trans (card_le_univ _))
end SparseV1.Rail
