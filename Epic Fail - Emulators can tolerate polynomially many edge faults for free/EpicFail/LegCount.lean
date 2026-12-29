import EpicFail.Legs
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {x y z u v : V} {l t : List V} {i j k m n D : ℕ} {r : Sym2 V → ℕ}

structure Diverge (H : Edges V) (B : Blocks V) (u x : V) (i j : ℕ) (l t : List V) : Prop where
  left : l.length = i
  right : t.length = j
  finish : l.getLastD u = t.getLastD x
  simple : (u::l).Nodup
  good : chain B u l
  inc : Within H u l
  inc' : Within H x t
  diff : ¬ (x::t) <:+ (u::l)

theorem shrink (p : Diverge H B u x i (j+1) (l ++ [z]) (t ++ [z]))
    (eq : l.getLastD u = t.getLastD x) : Diverge H B u x (i-1) j l t ∧ 0 < j ∧ 0 < i := by
  have hi := p.left
  have hj := p.right
  simp at hi hj
  have hn := p.simple
  rw [← List.cons_append,List.nodup_append] at hn
  have hd : ¬ (x::t) <:+ (u::l) := by
    rintro ⟨a,he⟩
    apply p.diff
    exact ⟨a,by rw [← List.cons_append,← List.cons_append,← List.append_assoc,he]⟩
  refine ⟨⟨by omega,hj,eq,hn.1,chain_cut p.good,p.inc.peel.1,p.inc'.peel.1,hd⟩,?_,by omega⟩
  by_contra! bad
  have ht := List.eq_nil_of_length_eq_zero (show t.length = 0 by omega)
  subst t
  change l.getLastD u = x at eq
  apply hd
  cases l with
  | nil => simp [← eq]
  | cons a l =>
    obtain ⟨b,hb⟩ := peel_last (by simp : 0 < (a::l).length) eq
    exact ⟨u::b,by rw [hb]; rfl⟩

variable [Fintype V]

/-- Lemma 6.3. A common final edge can be removed on both sides.
Only one arm needs the chain condition. -/
theorem leg_count (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r k B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (bound : ∀ u, (incident H u).card ≤ D) (u x : V) (len : 2*i+1 ≤ k) (j : ℕ) :
    ∃ S : Finset (List V × List V), S.card ≤ (i+1)*((m+1)*((k+1)*2))^i*D^j ∧
      ∀ l t, Diverge H B u x i (j+1) l t → (l,t) ∈ S := by
  let M := (m+1)*((k+1)*2)
  have hM : 0 < M := by unfold M; positivity
  have no : ∀ e, (e,e) ∉ B := fun e he => (lt_irrefl (r e)) (Finset.mem_filter.mp (hd.1 _ he).2).2
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    obtain ⟨T,hT,memT⟩ := walks bound x j
    have aux : ∀ y, ∃ S : Finset (List V), S.card ≤ M^i ∧
        ∀ l, Short H B u y (i+1) l → l ∈ S := fun y =>
      short_count (n := i+1) simple hi hd sparse u y (by omega)
    choose A cap mem using aux
    let S := T.biUnion fun t => (A (t.getLastD x)).image fun a =>
      (a.dropLast,t ++ [a.dropLast.getLastD u])
    have hs : S.card ≤ M^i*D^j := by
      rw [mul_comm]
      exact (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ =>
        Finset.card_image_le.trans (cap _))).trans (Nat.mul_le_mul_right _ hT)
    have other : ∃ R : Finset (List V × List V), R.card ≤ i*M^i*D^j ∧
        ∀ l t z, Diverge H B u x (i-1) j l t → 0 < j → 0 < i →
        s(l.getLastD u,z) ∈ H → (l ++ [z],t ++ [z]) ∈ R := by
      by_cases h : 0 < i ∧ 0 < j
      · obtain ⟨R,hR,memR⟩ := ih (j-1) (by omega) (i := i-1) (by omega)
        refine ⟨R.biUnion fun p => (nbr H (p.1.getLastD u)).image fun z =>
          (p.1 ++ [z],p.2 ++ [z]),?_,?_⟩
        · refine (Finset.card_biUnion_le_card_mul _ _ _ (fun p _ =>
            Finset.card_image_le.trans (deg bound _))).trans
            ((Nat.mul_le_mul_right _ hR).trans ?_)
          rw [mul_assoc _ (D^(j-1)),← pow_succ,Nat.sub_add_cancel h.2,Nat.sub_add_cancel h.1]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by omega)))
        intro l t z p _ _ hz
        rw [Nat.sub_add_cancel h.2] at memR
        exact Finset.mem_biUnion.mpr ⟨(l,t),memR l t p,Finset.mem_image.mpr
          ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩⟩
      · exact ⟨∅,by simp,fun _ _ _ _ hj hi => (h ⟨hi,hj⟩).elim⟩
    obtain ⟨R,hR,memR⟩ := other
    refine ⟨R ∪ S,(Finset.card_union_le _ _).trans ((Nat.add_le_add hR hs).trans ?_),?_⟩
    · change _ ≤ (i+1)*M^i*D^j
      exact le_of_eq (by ring)
    intro l t p
    obtain ⟨b,rfl⟩ := peel_last (show 0 < t.length by rw [p.right]; omega) p.finish.symm
    have hb := p.right
    simp at hb
    obtain ⟨inc,edge⟩ := p.inc'.peel
    rw [Sym2.eq_swap] at edge
    by_cases last : s(l.getLastD u,b.getLastD x) ∈ edges u l
    · generalize hz : l.getLastD u = z at p last ⊢
      obtain ⟨a,rfl,eq⟩ := peel_shared p.simple hz last
      obtain ⟨q,hj,hi⟩ := shrink p eq
      exact Finset.mem_union_left _ (memR a b z q hj hi p.inc.peel.2)
    · have sh := extended no p.good p.simple p.inc edge last
      rw [p.left] at sh
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,memT b hb inc,
        Finset.mem_image.mpr ⟨_,mem _ _ sh,by simp⟩⟩)
end EpicFail.Odd
