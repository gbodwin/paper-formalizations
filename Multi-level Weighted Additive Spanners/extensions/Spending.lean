import Failure
namespace MLWAS.Spending
open Finset Layer
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y : V} {A : Family V}
  {D : Edges V} {S : Finset V} {d r : ℕ}

/-- Number of newly installed edges on a previously covered pair. -/
def fee (G : Graph V) (H K : Edges V) (x y : V) :=
  if Covers G H (2*G.W) x y then (K \ H).card else 0

/-- Includes every printed run and allows an optional skip on covered
    pairs. The final natural number is the exact sum of fees. -/
inductive Pass (G : Graph V) (A : Family V) : Edges V → Edges V → Edges V → ℕ → Prop
  | stop (H : Edges V) : Pass G A H ∅ H 0
  | drop {x y : V} {D H K : Edges V} {r : ℕ} :
      s(x,y) ∉ D → Covers G H (2*G.W) x y → Pass G A H D K r →
      Pass G A H (insert s(x,y) D) K r
  | step {x y : V} {D H F K : Edges V} {d r : ℕ} :
      s(x,y) ∉ D → F ⊆ G.E → Trace G x y d F → Short G x y d →
      Pass G A (buy G A H F x y d) D K r →
      Pass G A H (insert s(x,y) D) K (fee G H (buy G A H F x y d) x y + r)

theorem account (h : Process G A H D K) : ∃ r, Pass G A H D K r := by
  induction h with
  | stop => exact ⟨_,.stop _⟩
  | next n s t d _ ih =>
    obtain ⟨r,j⟩ := ih
    exact ⟨_,.step n s t d j⟩
  | skip n nr _ ih =>
    obtain ⟨r,j⟩ := ih
    exact ⟨_,.drop n (fun k w => (nr ⟨k,w⟩).elim) j⟩

theorem free (G : Graph V) (A : Family V) (H D : Edges V) :
    ∃ K, Pass G A H D K 0 := by
  induction D using Finset.induction_on generalizing H with
  | empty => exact ⟨_,.stop _⟩
  | @insert e D n ih =>
    induction e using Sym2.ind with
    | _ x y =>
      by_cases c : Covers G H (2*G.W) x y
      · obtain ⟨_,p⟩ := ih H
        exact ⟨_,.drop n c p⟩
      have reach : ∃ d, Walk G G.E x y d := by
        by_contra h
        exact c (fun k w => (h ⟨k,w⟩).elim)
      obtain ⟨d,F,s,t,u⟩ := shortest reach
      obtain ⟨K,p⟩ := ih (buy G A H F x y d)
      exact ⟨K,by simpa only [fee,ite_eq_right c,Nat.zero_add] using Pass.step n s t u p⟩

theorem bill (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (tr : Trace G x y d F) (a : x ∈ S) (b : y ∈ S) :
    (buy G A H F x y d).card + (reached G A S H).card ≤
    H.card + (reached G A S (buy G A H F x y d)).card +
      fee G H (buy G A H F x y d) x y := by
  unfold buy
  split
  · have h : H ⊆ H ∪ F := subset_union_left
    have u := card_sdiff_add_card_eq_card h
    have j := card_sdiff_add_card_eq_card (reached_mono (G:=G) (A:=A) (S:=S) h)
    unfold fee
    split
    · omega
    next miss =>
      have bad : ¬ ∃ k, Walk G H x y k ∧ k ≤ d + 2*G.W := by
        rintro ⟨_,w,q⟩
        exact miss (fun i t => ⟨_,w,q.trans (Nat.add_le_add_right (short i t) _)⟩)
      have v := Guarded.bill p sub short tr a b bad
      have e := card_sdiff_add_card F H
      rw [union_comm] at e
      omega
  exact Nat.le_add_right .. 

theorem ends (h : s(x,y) ∈ requests S) : x ∈ S ∧ y ∈ S := by
  obtain ⟨⟨a,b⟩,m,f⟩ := mem_image.mp h
  have e := mem_product.mp (mem_filter.mp m).1
  rcases Sym2.eq_iff.mp f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

theorem tally (p : Ready G A H) (tr : Pass G A H D K r) (inc : D ⊆ requests S) :
    H ⊆ K ∧ Ready G A K ∧ H.card + r ≤ K.card ∧
    K.card + (reached G A S H).card ≤ H.card + (reached G A S K).card + r ∧
    ∀ x y, s(x,y) ∈ D → Covers G K (2*G.W) x y := by
  induction tr with
  | stop => exact ⟨Subset.rfl,p,by simp,by simp,by simp⟩
  | @drop x y D H K r n c _ ih =>
    obtain ⟨sub,k,u,v,w⟩ := ih p ((subset_insert ..).trans inc)
    refine ⟨sub,k,u,v,?_⟩
    intro a b h
    rcases mem_insert.mp h with e|e
    · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact c.mono sub
      exact c.rev.mono sub
    exact w a b e
  | @step x y D H F K d r n s t l _ ih =>
    obtain ⟨a,b⟩ := ends (inc (mem_insert_self ..))
    obtain ⟨⟨h,ok,_⟩,c⟩ := bought p s l t a b
    obtain ⟨sub,k,u,v,w⟩ := ih ok ((subset_insert ..).trans inc)
    have bd := bill p s l t a b
    refine ⟨h.trans sub,k,?_,by omega,?_⟩
    · have q := card_sdiff_add_card_eq_card h
      unfold fee
      split <;> omega
    intro z j m
    rcases mem_insert.mp m with e|e
    · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact c.mono sub
      exact c.rev.mono sub
    exact w z j e
end
end MLWAS.Spending
