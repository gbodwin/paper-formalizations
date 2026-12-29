import TokenProof.FromInput
import Extension.Pad
open SimpleGraph Finset Amplification
open scoped Classical
namespace TokenProof
noncomputable section
variable {n t p m u h k : ℕ}

def Adjusted (n p t m h k : ℕ) :=
  ∃ (u N : ℕ) (H : SimpleGraph (Fin N)) (Q : Finset (Fin N × Fin N)),
    t ≤ 32*u ∧ u ≤ 16*t*h^2 ∧
    n*t^(k-1) ≤ N ∧ N ≤ n*t^(k-1)+k*(u^(k-1)*(2*n+u))+k*k*u^k ∧
    t^k ≤ (terminals Q).card ∧ (terminals Q).card ≤ t^k + 2*u^k ∧
    p*t^(k-1) ≤ Q.card ∧ Q.card ≤ 3*(p*t^(k-1))+8*load h k*p*u^(k-1) ∧
    H.edgeFinset.card ≤ k*(u^(k-1)*(2*m+u))+k*k*u^k ∧
    ∀ F, Spans H F Q (2*k-1) → m*t^(k-1) ≤ 32^(k-1)*(8*load h (k-1))*F.edgeFinset.card

theorem finish {W : Type} [Fintype W] {H : SimpleGraph W} {P : Finset (W × W)}
    (hk : 0 < k) (hn : t ≤ n) (ht : t ≤ 2*p) (hp : p ≤ t^2)
    (lo : t ≤ 32*u) (hi : u ≤ 16*t*h^2) (pr : ProductBound H P (2*n) m p u h k) :
    Adjusted n p t m h k := by
  let N := n*t^(k-1)+Fintype.card W
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card (Fin N) by rw [Fintype.card_fin]; unfold N; omega)
  let R := Extension.liftP f P
  have pairs : R.card = P.card := Extension.lift_count false f P
  have terms : (terminals R).card = (terminals P).card := Extension.lift_count true f P
  have room : t^k ≤ (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin,power hk]
    exact (Nat.mul_le_mul_right _ hn).trans (Nat.le_add_right ..)
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq room
  have fit : p*t^(k-1) ≤ (S ×ˢ S).card := by
    rw [card_product,sz]
    by_cases e : t = 0
    · subst t; simp at hp; simp [hp]
    exact (Nat.mul_le_mul_right _ hp).trans (by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨A,sub,ca⟩ := exists_subset_card_eq fit
  let diag := S.image fun x => (x,x)
  let Q := R ∪ A ∪ diag
  have ds : diag ⊆ S ×ˢ S := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨hx,hx⟩
  have inc : R ⊆ Q := fun x hx => mem_union_left _ (mem_union_left _ hx)
  have qb : Q ⊆ R ∪ S ×ˢ S := by
    intro q hq
    rcases mem_union.mp hq with ha|ha
    · exact (mem_union.mp ha).elim (mem_union_left _) (fun e => mem_union_right _ (sub e))
    · exact mem_union_right _ (ds ha)
  have ts : terminals Q ⊆ terminals R ∪ S := by
    intro x hx
    rcases Detail.terminal_iff.mp hx with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · rcases mem_union.mp (qb hq) with r|r
      · exact mem_union_left _ (Detail.terminal_iff.mpr (Or.inl ⟨q,r,rfl⟩))
      exact mem_union_right _ (mem_product.mp r).1
    · rcases mem_union.mp (qb hq) with r|r
      · exact mem_union_left _ (Detail.terminal_iff.mpr (Or.inr ⟨q,r,rfl⟩))
      exact mem_union_right _ (mem_product.mp r).2
  refine ⟨u,N,H.map f,Q,lo,hi,Nat.le_add_right ..,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold N
    have := pr.nodes'
    omega
  · rw [← sz]
    exact card_le_card (fun x hx => Detail.terminal_iff.mpr (Or.inl
      ⟨(x,x),mem_union_right _ (mem_image_of_mem _ hx),rfl⟩))
  · have le := (card_le_card ts).trans (card_union_le ..)
    rw [terms,sz] at le
    have := pr.terms'
    omega
  · rw [← ca]
    exact card_le_card (fun _ ha => mem_union_left _ (mem_union_right _ ha))
  · have cd : diag.card ≤ 2*(p*t^(k-1)) :=
      card_image_le.trans ((sz.trans (power hk t)).le.trans
        ((Nat.mul_le_mul_right _ ht).trans_eq (mul_assoc ..)))
    have up := card_union_le (R ∪ A) diag
    have ub := card_union_le R A
    have := pr.pairs
    unfold Q
    omega
  · rw [Threshold.map_count]; exact pr.edges
  intro F hs
  have restr : Spans H (SimpleGraph.comap f F) P (2*k-1) := by
    refine ⟨fun _ _ e => map_adj_apply.mp (hs.1 e),?_⟩
    rintro ⟨x,y⟩ hxy
    apply (Threshold.reflect hs.1 x y).trans
    rw [← Threshold.preserve H f]
    exact hs.2 _ (inc (Extension.mapped f hxy))
  have sub' := card_le_card (edgeFinset_mono (map_comap_le f F))
  rw [Threshold.map_count] at sub'
  calc
    _ ≤ m*(32*u)^(k-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)
    _ = 32^(k-1)*(m*u^(k-1)) := by rw [mul_pow,mul_left_comm]
    _ ≤ _ := by
      rw [mul_assoc (32^(k-1))]
      exact Nat.mul_le_mul_left _ ((pr.hardness _ restr).trans (Nat.mul_le_mul_left _ sub'))

theorem repaired {V : Type} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V))
    (hh : 0 < h) (hk : 0 < k) :
    ∃ M, Spans G M P 0 ∧
      (∀ L, Spans G L P 0 → M.edgeFinset.card ≤ L.edgeFinset.card) ∧
      ((M.edgeFinset.card ≤ (terminals P).card ∧
        Output (Fintype.card V) P.card (terminals P).card M.edgeFinset.card k) ∨
       ((terminals P).card < M.edgeFinset.card ∧
        Adjusted (Fintype.card V) P.card (terminals P).card M.edgeFinset.card h k)) := by
  obtain ⟨M,hM,he,hmin⟩ := minimal G P
  refine ⟨M,hM,hmin,?_⟩
  by_cases small : M.edgeFinset.card ≤ (terminals P).card
  · exact Or.inl ⟨small,Matching.sparse (terminal_bounds P).1 (terminal_bounds P).2
      (card_le_univ _) small hk⟩
  have ht : 0 < (terminals P).card := by
    by_contra! hz
    have hp : P.card = 0 := by have := (terminal_bounds P).2; simp [Nat.eq_zero_of_le_zero hz] at this; exact card_eq_zero.mpr this
    have bot : Spans G ⊥ P 0 := by rw [card_eq_zero.mp hp]; simp [Spans]
    have hm := hmin _ bot
    have hb : (⊥ : SimpleGraph V).edgeFinset.card = 0 := by simp
    have hup := hm.trans_eq (by convert hb using 1; congr 1; ext; simp)
    omega
  obtain ⟨u,W,inst,H,A,l,r,pr⟩ := from_input hh hk he ht (by omega)
  exact Or.inr ⟨by omega,finish hk (card_le_univ _) (terminal_bounds P).1
    (terminal_bounds P).2 l r pr⟩
end
end TokenProof
