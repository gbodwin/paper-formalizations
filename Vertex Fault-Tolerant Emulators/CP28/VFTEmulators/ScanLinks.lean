import VFTEmulators.ScanWord
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

variable {D : Type} [DecidableEq D] [Fintype D]
def agree (G H : Graph D) := ∀ i j, i ≠ j → (s(i,j) ∈ G ↔ s(i,j) ∈ H)
def bonus (c : PathCoins D d) (b : ℕ) (h : List (Sym2 D)) (e : Sym2 D) :=
  links fun i j => ∃ l, completed b 3 h e l i j ∧ (c e l).val = 0
theorem bonusWord (c : PathCoins D d) (r : Sym2 D → ℕ)
    (h : List (Sym2 D)) (e : Sym2 D) (S : Graph D)
    (simple : ∀ i j, s(i,j) ∈ h.toFinset → i ≠ j)
    (step : h.toFinset = insert e S) (earlier : ∀ i ∈ S, r i < r e)
    (g : Sym2 D) (hg : g ∈ bonus c b h e) :
    g ∈ mix (draws r c) h.toFinset := by
  obtain ⟨⟨i,j⟩,m1,rfl⟩ := mem_image.mp hg
  obtain ⟨_,_,l,ok,hit⟩ := mem_filter.mp m1
  rcases casesList ok with a|⟨q,eq,h1,h2⟩
  · exact mem_union_left _ (by change s(i,j) ∈ _;rw [a,step];simp)
  subst l
  have m := ok.2.2.2.1
  rw [← List.mem_toFinset,wordLegs] at m
  have sub := (edgeChain simple q).mp ok.2.2.2.2.1
  refine mem_union_right _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,?_⟩,sub⟩,?_⟩)
  · unfold winsAt
    rw [lastEq earlier m (step ▸ sub)];exact hit
  change link q = s(i,j)
  dsimp only at h1 h2;rw [h1,h2];rfl

theorem bonusBack (c : PathCoins D d) (r : Sym2 D → ℕ)
    (h : List (Sym2 D)) (e : Sym2 D) (S : Graph D)
    (simple : ∀ i j, s(i,j) ∈ h.toFinset → i ≠ j)
    (step : h.toFinset = insert e S) (earlier : ∀ i ∈ S, r i < r e)
    (loc : ∀ l, localAt b h l) (q : Coin D) (hit : q ∈ draws r c)
    (sub : legs q ⊆ h.toFinset) (m : e ∈ legs q) (ne : q.1 ≠ q.2.1) :
    link q ∈ bonus c b h e := by
  have hit1 := (mem_filter.mp hit).2
  unfold winsAt at hit1
  rw [lastEq earlier m (step ▸ sub)] at hit1
  refine mem_image.mpr ⟨(q.1,q.2.1),mem_filter.mpr ⟨mem_univ _,ne,word q,?_,hit1⟩,rfl⟩
  refine ⟨?_,?_,?_,?_,(edgeChain simple q).mpr sub,loc _⟩
  · obtain ⟨_,_,_,_|_⟩ := q <;> rfl
  · obtain ⟨_,_,_,_|_⟩ := q <;> rfl
  · obtain ⟨_,_,_,_|_⟩ := q <;> simp [word]
  rw [← List.mem_toFinset,wordLegs];exact m

theorem increment (c : PathCoins D d) (r : Sym2 D → ℕ)
    (h : List (Sym2 D)) (e : Sym2 D) (S G : Graph D)
    (simple : ∀ i j, s(i,j) ∈ h.toFinset → i ≠ j)
    (step : h.toFinset = insert e S) (earlier : ∀ i ∈ S, r i < r e)
    (loc : ∀ l, localAt b h l) (old : agree G (mix (draws r c) S)) :
    agree (insert e G ∪ bonus c b h e) (mix (draws r c) h.toFinset) := by
  intro i j ne
  rw [mem_union,mem_insert,old _ _ ne]
  constructor
  · rintro ((eq|g)|g)
    · exact mem_union_left _ (by rw [eq,step];simp)
    · rcases mem_union.mp g with g|g
      · exact mem_union_left _ (by rw [step];exact mem_insert_of_mem g)
      obtain ⟨q,mq,t1⟩ := mem_image.mp g
      obtain ⟨hit,sub⟩ := mem_filter.mp mq
      exact mem_union_right _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨hit,by
        rw [step];exact sub.trans (subset_insert ..)⟩,t1⟩)
    exact bonusWord c r h e S simple step earlier _ g
  intro a
  rcases mem_union.mp a with g|g
  · rw [step,mem_insert] at g
    exact .inl (g.imp_right (mem_union_left _))
  obtain ⟨q,mq,t1⟩ := mem_image.mp g
  obtain ⟨hit,sub⟩ := mem_filter.mp mq
  by_cases useE : e ∈ legs q
  · have diff : q.1 ≠ q.2.1 := by
      rcases Sym2.eq_iff.mp t1 with ⟨l,k⟩|⟨l,k⟩ <;> rw [l,k]
      · exact ne
      exact ne.symm
    right;rw [← t1];exact bonusBack c r h e S simple step earlier loc q hit sub useE diff
  left;right;apply mem_union_right
  refine mem_image.mpr ⟨q,mem_filter.mpr ⟨hit,?_⟩,t1⟩
  rw [step] at sub
  exact fun a m1 => (mem_insert.mp (sub m1)).resolve_left fun eq => useE (eq ▸ m1)

end
end VFTEmulators.Gadget
