import Amplification.Line
open SimpleGraph Finset Amplification
open scoped Classical
namespace AuthorReview.BCE
noncomputable section
abbrev V (q D : ℕ) := Fin (q*D) ⊕ (Fin q × Fin D)
variable {q D : ℕ}
def step (A : Finset (V q D)) : V q D → V q D → Prop
  | .inl x, .inr y => Sum.inl x ∈ A ∧ y.2.val = 0
  | .inr x, .inr y => x.1 = y.1 ∧ x.2.val+1 = y.2.val
  | _, _ => False
def net (A : Finset (V q D)) := fromRel (step A)
def G (q D : ℕ) := net (univ : Finset (V q D))
def height : V q D → ℕ
  | .inl _ => 0
  | .inr y => y.2.val+1
lemma forward {a b : V q D} (h : step univ a b) : height a+1 = height b := by
  cases a <;> cases b <;> simp [step,height] at h ⊢ <;> simp [h]
lemma walk_bound {a b : V q D} (w : (G q D).Walk a b) :
    height b ≤ height a + w.length := by
  induction w with
  | nil => simp
  | cons e p ih =>
    rw [Walk.length_cons]
    rcases ((fromRel_adj ..).mp e).2 with h|h <;> have := forward h <;> omega

lemma column (x : Fin (q*D)) (c : Fin q) (i : ℕ) (hi : i < D) :
    ∃ w : (G q D).Walk (.inl x) (.inr (c,⟨i,hi⟩)), w.length = i+1 := by
  induction i with
  | zero =>
    have h : (G q D).Adj (.inl x) (.inr (c,⟨0,hi⟩)) :=
      (fromRel_adj ..).mpr ⟨by simp, .inl ⟨mem_univ _,rfl⟩⟩
    exact ⟨h.toWalk,rfl⟩
  | succ i ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    have h : (G q D).Adj (.inr (c,⟨i,by omega⟩)) (.inr (c,⟨i+1,hi⟩)) :=
      (fromRel_adj ..).mpr ⟨by simp [Fin.ext_iff],.inl ⟨rfl,rfl⟩⟩
    exact ⟨w.append h.toWalk, by simp [hw]⟩

def tip (hd : 0 < D) (c : Fin q) : V q D := .inr (c,⟨D-1,by omega⟩)
theorem tip_distance (hd : 0 < D) (x : Fin (q*D)) (c : Fin q) :
    (G q D).edist (.inl x) (tip hd c) = D := by
  obtain ⟨w,hw⟩ := column x c (D-1) (by omega)
  apply le_antisymm
  · exact (edist_le w).trans_eq (by rw [hw,Nat.sub_add_cancel hd])
  obtain ⟨p,hp⟩ := w.reachable.exists_walk_length_eq_edist
  unfold tip
  rw [← hp,ENat.natCast_le_natCast]
  have hb := walk_bound p
  simp only [height] at hb
  omega

lemma order (hd : 0 < D) : Fintype.card (V q D) / D = 2*q := by
  simp only [V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [← add_mul,Nat.mul_div_cancel _ hd,two_mul]

lemma first {U : Type} {P : Finset (U × U)} {x y : U} (h : (x,y) ∈ P) : x ∈ terminals P :=
  mem_union_left _ (mem_image_of_mem Prod.fst h)
lemma last {U : Type} {P : Finset (U × U)} {x y : U} (h : (x,y) ∈ P) : y ∈ terminals P :=
  mem_union_right _ (mem_image_of_mem Prod.snd h)

theorem terminal_count (hq : 0 < q) (hd : 0 < D) (P : Finset (V q D × V q D))
    (covers : ∀ x y, (G q D).edist x y = D → (x,y) ∈ P) :
    q*D ≤ (terminals P).card := by
  let f : Fin (q*D) → V q D := Sum.inl
  have sub : univ.image f ⊆ terminals P := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact first (covers _ _ (tip_distance hd x ⟨0,hq⟩))
  simpa only [card_image_of_injective _ (show Function.Injective f from Sum.inl_injective),
    card_univ,Fintype.card_fin] using card_le_card sub

theorem mismatch (hq : 0 < q) (C : ℕ) (hc : 2*C < D) (P : Finset (V q D × V q D))
    (covers : ∀ x y, (G q D).edist x y = D → (x,y) ∈ P) :
    C * (Fintype.card (V q D) / D) < (terminals P).card := by
  have hd : 0 < D := by omega
  rw [order hd]
  exact lt_of_eq_of_lt (by ring : C*(2*q) = q*(2*C))
    ((Nat.mul_lt_mul_of_pos_left hc hq).trans_le (terminal_count hq hd P covers))
end
end AuthorReview.BCE
