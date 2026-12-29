import VeryFaulty.Join

namespace VeryFaulty.Unit
open Finset Sum

def links (S T : Tree) := (univ : Finset (S.L × T.L)).image fun z => (S.leaf z.1,T.leaf z.2)
def core (S T : Tree) := join S.graph T.graph (links S T)

theorem cap {V : Type} {I G : Edges V} {φ : V → ℕ} (h : Feasible G one φ) (s : I ⊆ G)
    (d : ℕ) : Feasible I one (fun x => min (φ x) d) := by
  intro x y he
  have := h (s he)
  simp only [one] at this ⊢
  omega

theorem omission {S T : Tree} {h g a b : ℕ} {i : S.L} {j : T.L}
    (hs : Select S h a i) (ht : Select T g b j)
    (H : Edges (S.V ⊕ T.V)) (sub : H ⊆ core S T)
    (missing : (inl (S.leaf i),inr (T.leaf j)) ∉ H) :
    Gap (core S T) H (inl S.root) (inr T.root) (h+g) 2 := by
  obtain ⟨F,hF,nF,d,_,p,φ,hφ,hx,hu,ho⟩ := hs
  obtain ⟨D,hD,nD,e,_,q,ψ,hψ,hy,hv,hp⟩ := ht
  have he : (S.leaf i,T.leaf j) ∈ links S T := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  let A := fun x => min (φ x) (d+2)
  let C := fun y => d+1+e+2 - min (ψ y) (e+2)
  refine ⟨fail F D,fail_sub hF hD,fail_card.trans (Nat.add_le_add nF nD),_,
    survive p q.reverse he,Sum.elim A C,?_,?_,?_⟩
  · apply joined_potential sub
    · exact cap hφ (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) _
    · intro x y hxy
      have := hψ (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _) hxy)
      simp only [C,one] at this ⊢
      omega
    · intro x y hxy hh
      obtain ⟨⟨u,v⟩,_,heq⟩ := mem_image.mp hxy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      simp only [A,C]
      by_cases hi : u = i
      · subst u
        have := hp v (fun he => missing (he ▸ hh))
        omega
      · have := ho u hi
        by_cases hj : v = j
        · subst v; omega
        · have := hp v hj; omega
  · simp [A,hx]
  · simp [C,hy]

theorem missing_link {S T : Tree} (hs : Function.Injective S.leaf)
    (ht : Function.Injective T.leaf) (H : Edges (S.V ⊕ T.V))
    (hc : H.card < Fintype.card S.L * Fintype.card T.L) :
    ∃ i j, (inl (S.leaf i),inr (T.leaf j)) ∉ H := by
  by_contra! hall
  have h : (univ : Finset (S.L × T.L)).card ≤ H.card := by
    apply card_le_card_of_injOn (fun z => (inl (S.leaf z.1),inr (T.leaf z.2)))
    · exact fun z _ => hall z.1 z.2
    · intro x _ y _ he
      exact Prod.ext (hs (inl.inj (Prod.mk.inj he).1)) (ht (inr.inj (Prod.mk.inj he).2))
  exact hc.not_ge (by simpa using h)

/-- Lemma 3.3 with the selector property made explicit. -/
theorem lemma33 {S T : Tree} {h g a b : ℕ} (hs : Good S h a) (ht : Good T g b)
    (H : Edges (S.V ⊕ T.V)) (ft : FT (core S T) H one {(inl S.root,inr T.root)} (h+g) 1)
    (i : S.L) (j : T.L) : (inl (S.leaf i),inr (T.leaf j)) ∈ H := by
  by_contra hn
  exact (omission (hs.choose i) (ht.choose j) H ft.1 hn).blocks (mem_singleton_self _) (by decide) ft

structure Block where
  V : Type
  [fv : Fintype V]
  [de : DecidableEq V]
  E : Edges V
  s : V
  t : V

attribute [instance] Block.fv Block.de
structure Hard (A : Block) (f g k : ℕ) : Prop where
  clean : Clean A.E
  distinct : A.s ≠ A.t
  gap : ∀ H ⊆ A.E, H.card < k → Gap A.E H A.s A.t f g

def single (T : Tree) : Block :=
  ⟨T.V ⊕ T.V,core T T,inl T.root,inr T.root⟩

theorem hardSingle {T : Tree} {h b : ℕ} (ht : Good T h b) :
    Hard (single T) (2*h) 2 (Fintype.card T.L ^ 2) := by
  refine ⟨clean_join ht.simple ht.simple,(by intro h; cases h),?_⟩
  intro H sub hc
  obtain ⟨i,j,hn⟩ := missing_link ht.inj ht.inj H (by rw [pow_two] at hc; exact hc)
  rw [two_mul]
  exact omission (ht.choose i) (ht.choose j) H sub hn

def series (A B : Block) : Block :=
  ⟨A.V ⊕ B.V,join A.E B.E {(A.t,B.s)},inl A.s,inr B.t⟩

theorem hardSeries {A B : Block} {f g a b k : ℕ} (l : Hard A f a k) (r : Hard B g b k) :
    Hard (series A B) (f+g) (a+b) k := by
  refine ⟨clean_join l.clean r.clean,(by intro h; cases h),?_⟩
  intro H sub hc
  change Edges (A.V ⊕ B.V) at H
  apply chain_gap sub
  · exact l.gap _ (fun _ he => (mem_filter.mp he).1) (lt_of_le_of_lt (restrict_card inl_injective) hc)
  · exact r.gap _ (fun _ he => (mem_filter.mp he).1) (lt_of_le_of_lt (restrict_card inr_injective) hc)

theorem repeatBlock {A : Block} {f a k : ℕ} (l : Hard A f a k) (q : ℕ) (hq : 0 < q) :
    ∃ B : Block, Fintype.card B.V = q * Fintype.card A.V ∧ Hard B (f*q) (a*q) k := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hz : q = 0
    · subst q
      exact ⟨A,by simp,by simpa⟩
    obtain ⟨B,hb,hh⟩ := ih (by omega)
    refine ⟨series B A,?_,?_⟩
    · change Fintype.card (B.V ⊕ A.V) = _
      rw [Fintype.card_sum,hb,Nat.succ_mul]
    · rw [Nat.mul_succ,Nat.mul_succ]
      exact hardSeries hh l

end VeryFaulty.Unit
