import LocalDelete
namespace Better.Greedy
open Finset
variable {V : Type*} [Fintype V] {G J : SimpleGraph V} {P : Arcs V} {S : Finset V} {D : ℕ}

/-- Factor the cluster inequality at a specified support, retaining the
original offsets even for a disconnected final subgraph. -/
theorem labeled (H : Arcs V) (le : H ⊆ arcs G)
    {R : Routing (arcs G) H P} (L : (e : ↥H) → Label R e)
    (src : Sources P S) (hd : Diameter (arcs G) S D) :
    H.card ^ 2 ≤ Fintype.card V * (P.card * (S.card * (2*D+1)) + H.card) := by
  classical
  let head := fun e : ↥H => e.val.2
  let B := (H.attach ×ˢ H.attach).filter (fun e => head e.1 = head e.2 ∧ e.1 ≠ e.2)
  let charge := fun p : ↥H × ↥H =>
    ((L p.1).d.val, (L p.2).d.val.1, (L p.2).i + D - (L p.1).i)
  have bound : B.card ≤ (P ×ˢ S ×ˢ range (2*D+1)).card := by
    apply card_le_card_of_injOn charge
    · intro p h
      have hh := (mem_filter.mp h).2.1
      have a := (L p.2).offset (L p.1) le src hd (Eq.symm hh)
      exact mem_product.mpr ⟨(L p.1).d.property.1,mem_product.mpr
        ⟨src _ (L p.2).d.property.1,mem_range.mpr (show (L p.2).i+D-(L p.1).i < 2*D+1 by omega)⟩⟩
    · rintro ⟨e,u⟩ h ⟨f,v⟩ k eq
      obtain ⟨h₁,ne⟩ := (mem_filter.mp h).2
      obtain ⟨h₂,nf⟩ := (mem_filter.mp k).2
      change e.val.2 = u.val.2 at h₁
      change f.val.2 = v.val.2 at h₂
      simp only [charge,Prod.mk.injEq] at eq
      obtain ⟨hval,hs,off⟩ := eq
      have he : (L e).d = (L f).d := Subtype.ext hval
      have a := (L e).offset (L u) le src hd h₁
      have b := (L f).offset (L v) le src hd h₂
      have hi : (L e).i = (L f).i := by
        rcases lt_trichotomy (L e).i (L f).i with lt|r|lt
        · exact False.elim (nf ((L e).splice (L f) (L u) (L v) h₁ h₂ he hs lt (by omega)))
        · exact r
        · exact False.elim (ne ((L f).splice (L e) (L v) (L u) h₂ h₁ he.symm hs.symm lt (by omega)))
      have ef := (L e).sameIndex (L f) le he hi
      subst f
      exact Prod.ext rfl ((L u).sameHead (L v) le hs (h₁.symm.trans h₂))
  rw [card_product,card_product,card_range] at bound
  have c := collision_bound H.attach head
  rw [card_attach] at c
  exact c.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _))

theorem Final.quadratic (h : Final G J P) (src : Sources P S) (hd : Diameter (arcs G) S D) :
    J.edgeSet.ncard ^ 2 ≤ Fintype.card V * (P.card * (S.card * (2*D+1)) + J.edgeSet.ncard) := by
  obtain ⟨H,le,c,R,⟨L⟩⟩ := h.witness
  have bound := labeled H le L src hd
  by_cases small : J.edgeSet.ncard ≤ Fintype.card V
  · rw [sq]
    exact Nat.mul_le_mul small (Nat.le_add_left _ _)
  have a := Nat.mul_le_mul_left (H.card-J.edgeSet.ncard) (le_of_not_ge small)
  rw [Nat.sub_mul,Nat.sub_mul] at a
  have b := Nat.mul_le_mul_left (Fintype.card V) c
  have f := Nat.mul_le_mul_right H.card c
  have g := Nat.mul_le_mul_right J.edgeSet.ncard c
  rw [Nat.mul_comm _ (Fintype.card V),Nat.mul_comm J.edgeSet.ncard (Fintype.card V)] at a
  rw [Nat.mul_add,sq] at bound ⊢
  nlinarith

/-- Lemma 8 on the actual output of any edge order. -/
theorem size [DecidableEq V] (es : List (Sym2 V)) (P : Arcs V) (S : Finset V) (D : ℕ)
    (src : ∀ p ∈ P, p.1 ∈ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (Delete.graph es.toFinset).edist x y ≤ D) :
    ((Delete.graph (Delete.output es P)).edgeSet.ncard:ℝ) ≤ 3*((Fintype.card V:ℝ)+
      ((Fintype.card V:ℝ)*((P.card*S.card*D:ℕ):ℝ))^(1/2:ℝ)) := by
  classical
  have h := execute es P
  by_cases z : D = 0
  · subst D
    obtain ⟨T,sub,c,R,⟨L⟩⟩ := h.witness
    have sz : T.card ≤ Fintype.card V := by
      rw [← card_attach,← card_univ]
      apply card_le_card_of_injOn (fun e : ↥T => e.val.2)
      · exact fun _ _ => mem_univ _
      intro e _ f _ eq
      have he := hd _ (src _ (L e).d.property.1) _ (src _ (L f).d.property.1)
      simp only [Nat.cast_zero,nonpos_iff_eq_zero,SimpleGraph.edist_eq_zero_iff] at he
      exact (L e).sameHead (L f) sub he eq
    apply (Nat.cast_le.mpr (c.trans sz)).trans
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_left
      (by positivity) (by norm_num))
  have dia : Diameter (arcs (Delete.graph es.toFinset)) S D := by
    intro x y hx hy
    obtain ⟨m,e,l⟩ := ENat.le_natCast_iff.mp (hd x hx y hy)
    exact ⟨m,l,Balls.walk_of_edist e⟩
  apply cluster_rate
  apply (h.quadratic src dia).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact (Nat.mul_le_mul_left P.card (Nat.mul_le_mul_left S.card
    (show 2*D+1 ≤ 3*D by omega))).trans (by ring_nf; exact le_rfl)
end Better.Greedy
