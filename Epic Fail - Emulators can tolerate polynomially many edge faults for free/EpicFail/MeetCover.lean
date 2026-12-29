import EpicFail.Positions
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {h m D : ℕ}

theorem orientation (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (bound : ∀ u, (incident H u).card ≤ D) (pos : 0 < h) (u v x y : V) :
    ∃ S : Finset (List V × List V), S.card ≤ (2*h-1)*positionCost h m D ∧
      ∀ l t a b, SCUM H r B h u v l t → s(x,y) ∈ insert s(u,v) (partners B s(u,v)) →
        Within H x a → Within H y b → a.length + b.length = 2*h →
        l.getLastD u = a.getLastD x → t.getLastD v = b.getLastD y →
        spine u v l t ≠ spine x y a b → (spine u v l t,spine x y a b) ∈ S := by
  have aux := fun i : Fin (2*h-1) => position simple hi hd sparse bound pos u v x y
    (show i.val + (2*h-2-i.val) = 2*h-2 by omega)
  choose T cap mem using aux
  refine ⟨Finset.univ.biUnion T,?_,?_⟩
  · simpa using Finset.card_biUnion_le_card_mul Finset.univ T _ (fun i _ => cap i)
  intro l t a b hp he ia ib sum eq eq' ne
  obtain ⟨_,pa,pb,_⟩ := both_legs pos hp he ia ib eq eq'
  let i : Fin (2*h-1) := ⟨a.length-1,by omega⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem i l t a b hp he ia ib
    (by unfold i; simp; omega) (by unfold i; simp; omega) eq eq' ne⟩

theorem ordered_cover (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (bound : ∀ u, (incident H u).card ≤ D) (pos : 0 < h) :
    ∃ S : Finset (List V × List V), S.card ≤ H.card*((m+1)*(2*((2*h-1)*positionCost h m D))) ∧
      ∀ p q, Valid H r B h p → Valid H r B h q → endpoints p = endpoints q →
        p ≠ q → r q.1 ≤ r p.1 → (line p,line q) ∈ S := by
  choose T cap mem using orientation simple hi hd sparse bound pos
  let U := fun (e b : Sym2 V) =>
    T (Three.ends e).1 (Three.ends e).2 (Three.ends b).1 (Three.ends b).2 ∪
    T (Three.ends e).1 (Three.ends e).2 (Three.ends b).2 (Three.ends b).1
  let A := fun e => (insert e (partners B e)).biUnion (U e)
  refine ⟨H.biUnion A,?_,?_⟩
  · apply Finset.card_biUnion_le_card_mul
    intro e he
    refine (Finset.card_biUnion_le_card_mul _ _ _ ?_).trans
      (Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (sparse _ he))))
    intro b _
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (cap _ _ _ _) (cap _ _ _ _))
  intro p q hp hq eq ne le
  obtain ⟨x,y,a,b,he,hm,ia,ib,sum,hx,hy⟩ := force simple hi hd hp hq eq le
  have mid := hp.middle
  rw [Three.spec] at mid
  have neq : line p ≠ spine x y a b := fun h => ne (line_inj hp hq (h.trans hm.symm))
  rw [hm]
  refine Finset.mem_biUnion.mpr ⟨p.1,mid,Finset.mem_biUnion.mpr ⟨s(x,y),he,?_⟩⟩
  have he' : s(x,y) ∈ insert s((Three.ends p.1).1,(Three.ends p.1).2)
      (partners B s((Three.ends p.1).1,(Three.ends p.1).2)) := by rw [Three.spec]; exact he
  have seen := mem _ _ _ _ _ _ _ _ hp he' ia ib sum hx hy neq
  apply Finset.mem_union.mpr
  rcases Sym2.eq_iff.mp (Three.spec s(x,y)) with ⟨hx',hy'⟩|⟨hy',hx'⟩
  · left; rw [hx',hy']; exact seen
  · right; rw [hx',hy']; exact seen

theorem unordered_cover (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (bound : ∀ u, (incident H u).card ≤ D) (pos : 0 < h) :
    ∃ S : Finset (List V × List V), S.card ≤ 2*(H.card*((m+1)*(2*((2*h-1)*positionCost h m D)))) ∧
      ∀ p q, Valid H r B h p → Valid H r B h q → endpoints p = endpoints q →
        p ≠ q → (line p,line q) ∈ S := by
  obtain ⟨S,hs,mem⟩ := ordered_cover simple hi hd sparse bound pos
  refine ⟨S ∪ S.image Prod.swap,?_,?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs (Finset.card_image_le.trans hs))
  intro p q hp hq eq ne
  rcases le_total (r q.1) (r p.1) with le|le
  · exact Finset.mem_union_left _ (mem p q hp hq eq ne le)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(line q,line p),
      mem q p hq hp eq.symm ne.symm le,rfl⟩)
end EpicFail.Odd
