import AuthorReview.BCE
open SimpleGraph Finset Amplification
open scoped Classical
namespace AuthorReview.BCE
noncomputable section
variable {q D : ℕ}

lemma net_upper (A : Finset (V q D)) (hd : 0 < D) :
    (net A).edgeFinset.card ≤ A.card*q + q*(D-1) := by
  let head := (A ×ˢ (univ : Finset (Fin q))).image
    (fun p => s(p.1,(Sum.inr (p.2,⟨0,hd⟩) : V q D)))
  let tail := (univ : Finset (Fin q × Fin (D-1))).image (fun p =>
    s((Sum.inr (p.1,⟨p.2.val,by omega⟩) : V q D),Sum.inr (p.1,⟨p.2.val+1,by omega⟩)))
  have aux (x y : V q D) (h : step A x y) : s(x,y) ∈ head ∪ tail := by
    rcases y with y|⟨c,j⟩
    · cases x <;> contradiction
    rcases x with x|⟨a,i⟩
    · refine mem_union_left _ (mem_image.mpr ⟨(.inl x,c),mem_product.mpr ⟨h.1,mem_univ _⟩,?_⟩)
      have eq : (⟨0,hd⟩ : Fin D) = j := Fin.ext h.2.symm
      simp [eq]
    · have e : a = c := h.1
      have f : i.val+1 = j.val := h.2
      subst a
      refine mem_union_right _ (mem_image.mpr ⟨(c,⟨i.val,by omega⟩),mem_univ _,?_⟩)
      have eq : (⟨i.val+1,by omega⟩ : Fin D) = j := Fin.ext f
      simp [eq]
  have sub : (net A).edgeFinset ⊆ head ∪ tail := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have h : (net A).Adj a b := mem_edgeFinset.mp he
      rcases ((fromRel_adj ..).mp h).2 with h|h
      · exact aux _ _ h
      · rw [Sym2.eq_swap]; exact aux _ _ h
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

def foldX (A : Finset (V q D)) (z : Fin (q*D)) : V q D → V q D
  | .inl x => if Sum.inl x ∈ A then .inl x else .inl z
  | .inr y => .inr y

lemma fixed (A : Finset (V q D)) (z : Fin (q*D)) {x : V q D} (h : x ∈ A) :
    foldX A z x = x := by cases x <;> simp [foldX,h]

theorem fold_preserves (P : Finset (V q D × V q D)) (A : Finset (V q D))
    (h : terminals P ⊆ A) (z : Fin (q*D)) (hz : Sum.inl z ∈ A) :
    Spans (G q D) (net A) P 0 := by
  have mono (a b : V q D) (e : step A a b) : step univ a b := by
    cases a <;> cases b <;> simp [step] at e ⊢ <;> tauto
  have fwd (a b : V q D) (e : step univ a b) :
      (net A).Adj (foldX A z a) (foldX A z b) := by
    rcases b with b|b
    · cases a <;> contradiction
    rcases a with a|a
    · apply (fromRel_adj ..).mpr
      simp only [foldX]
      split <;> exact ⟨by simp,.inl ⟨by assumption,e.2⟩⟩
    · have ne : a ≠ b := by
        intro eq
        subst b
        have : a.2.val+1 = a.2.val := e.2
        omega
      exact (fromRel_adj ..).mpr ⟨by simp [foldX,ne],.inl e⟩
  let f : G q D →g net A := ⟨foldX A z,fun {a b} e => by
    rcases ((fromRel_adj ..).mp e).2 with h|h
    · exact fwd _ _ h
    · exact (fwd _ _ h).symm⟩
  constructor
  · intro a b e
    exact (fromRel_adj ..).mpr ⟨e.ne,((fromRel_adj ..).mp e).2.imp (mono a b) (mono b a)⟩
  rintro ⟨a,b⟩ hab
  simp only [Nat.cast_zero,add_zero]
  by_cases r : (G q D).Reachable a b
  · obtain ⟨p,hp⟩ := r.exists_walk_length_eq_edist
    have fa : f a = a := fixed _ _ (h (first hab))
    have fb : f b = b := fixed _ _ (h (last hab))
    simpa only [Walk.length_map,hp,fa,fb] using edist_le (p.map f)
  · rw [edist_eq_top_of_not_reachable r]; exact le_top

theorem small_preserver (hq : 0 < q) (hd : 0 < D) (P : Finset (V q D × V q D)) :
    ∃ H, Spans (G q D) H P 0 ∧ H.edgeFinset.card ≤ ((terminals P).card+D)*q := by
  let z : Fin (q*D) := ⟨0,Nat.mul_pos hq hd⟩
  let A := insert (Sum.inl z) (terminals P)
  refine ⟨net A,fold_preserves _ _ (subset_insert ..) z (mem_insert_self ..),
    (net_upper _ hd).trans ?_⟩
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right q (card_insert_le ..)) _).trans
  rw [mul_comm q (D-1),← add_mul,add_assoc,Nat.add_sub_of_le hd]

theorem restriction_fails (C K : ℕ) (hq : 2*K < q) (hd : 4*C*K < D)
    (P : Finset (V q D × V q D)) (ht : (terminals P).card ≤ C*(Fintype.card (V q D)/D)) :
    ∃ H, Spans (G q D) H P 0 ∧ K*H.edgeFinset.card < D*q^2 := by
  have hd' : 0 < D := by omega
  have hq' : 0 < q := by omega
  rw [order hd'] at ht
  obtain ⟨H,h,he⟩ := small_preserver hq' hd' P
  refine ⟨H,h,(Nat.mul_le_mul_left K (he.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right ht _)))).trans_lt ?_⟩
  have a := Nat.mul_lt_mul_of_pos_right hd (Nat.mul_pos hq' hq')
  have b := Nat.mul_lt_mul_of_pos_right hq (Nat.mul_pos hd' hq')
  nlinarith only [a,b]
end
end AuthorReview.BCE
