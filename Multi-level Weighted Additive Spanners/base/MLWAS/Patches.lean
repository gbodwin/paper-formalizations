import MLWAS.Greedy
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

def buyPatch (G : Graph V) (H : Edges V) (x y : V) (i k : ℕ) :=
  if need G H x y i ≤ 2*k then patch G H x y i else ∅

def attachAll (G : Graph V) (H : Edges V) (S M : Finset V) (k : ℕ) :=
  (M ×ˢ S ×ˢ range (width G)).biUnion fun p =>
    buyPatch G H p.2.1 p.1 (dist0 G p.2.1 p.1+p.2.2) k

variable {M : Finset V}

theorem attach_sub : attachAll G H S M k ⊆ G.E := by
  intro e he
  obtain ⟨p,_,h⟩ := mem_biUnion.mp he
  unfold buyPatch at h
  split at h
  · exact patch_sub h
  · exact (notMem_empty _ h).elim

theorem attach_card : (attachAll G H S M k).card ≤ M.card * (S.card * width G) * (2*k) := by
  apply card_biUnion_le.trans
  conv_rhs => rw [← card_range (width G),← card_product,← card_product]
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro p _
  unfold buyPatch
  split
  next h => exact h
  next => simp

theorem route (h : H ⊆ K) (a : attachAll G H S M k ⊆ K)
    (hx : x ∈ S) (hz : z ∈ M) (ok : Within G G.E x z i)
    (lo : dist0 G x z ≤ i) (hi : i ≤ dist0 G x z + 2*G.W)
    (cheap : need G H x z i ≤ 2*k) :
    Within G K x z i := by
  have w : i-dist0 G x z ∈ range (width G) := mem_range.mpr (by unfold width;omega)
  have goal : patch G H x z i ⊆ K := by
    intro e he
    apply a
    apply mem_biUnion.mpr
    refine ⟨(z,x,i-dist0 G x z),mem_product.mpr ⟨hz,mem_product.mpr ⟨hx,w⟩⟩,?_⟩
    change e ∈ buyPatch G H x z (dist0 G x z+(i-dist0 G x z)) k
    rwa [Nat.add_sub_of_le lo,buyPatch,ite_eq_left cheap]
  obtain ⟨t,ht,r⟩ := (patch_best H ok).2.1
  exact ⟨_,ht,r.mono (union_subset h goal)⟩

variable [Fintype V] {B : ℕ}

def tasks (G : Graph V) (H : Edges V) (B k : ℕ) :=
  (((demandsReach G univ).attach.image fun e =>
    region H (demandTrip G univ e) k)).filter fun A => B*k ≤ A.card

theorem tasks_size (G : Graph V) (H : Edges V) (B k : ℕ) :
    (tasks G H B k).card ≤ Fintype.card V * Fintype.card V := by
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  rw [card_attach]
  exact (card_le_univ _).trans (by simp)

theorem choose_hubs (G : Graph V) (H : Edges V) (b : 0 < B) (n : Fintype.card V ≤ B*B)
    (k : ℕ) (hk : 0 < k) :
    ∃ M : Finset V, M.card*k ≤ hubBits V*(2*B) ∧
      ∀ A ∈ tasks G H B k, ∃ z ∈ M, z ∈ A :=
  cover_sets (fun _ h => (mem_filter.mp h).2) (tasks_size ..) hk b n

structure Param (V : Type) [Fintype V] where
  B : ℕ
  pos : 0 < B
  sq : Fintype.card V ≤ B*B

def hubsAt (G : Graph V) (H : Edges V) (p : Param V) (j : ℕ) :=
  (choose_hubs G H p.pos p.sq (scale j) (by unfold scale; positivity)).choose

def finish (G : Graph V) (H : Edges V) (S : Finset V) (p : Param V) :=
  H ∪ (range (levels G)).biUnion fun j =>
    attachAll G H (active G S) (hubsAt G H p j) (scale j)

variable {p : Param V} {draw : Fin N → Sym2 V}

theorem finish_sub (sub : H ⊆ G.E) : finish G H S p ⊆ G.E := by
  refine union_subset sub ?_
  intro e he
  obtain ⟨j,_,h⟩ := mem_biUnion.mp he
  exact attach_sub h

theorem finish_size (G : Graph V) (H : Edges V) (S : Finset V) (p : Param V) :
    (finish G H S p).card ≤ H.card +
      levels G * (4*p.B*hubBits V*(active G S).card*width G) := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  conv_rhs => rw [← card_range (levels G),← smul_eq_mul]
  apply sum_le_card_nsmul
  intro j _
  have h : (hubsAt G H p j).card*scale j ≤ hubBits V*(2*p.B) :=
    (choose_hubs G H p.pos p.sq (scale j) (by unfold scale; positivity)).choose_spec.1
  apply attach_card.trans
  convert Nat.mul_le_mul_right ((active G S).card*width G*2) h using 1 <;> ring

theorem finish_covers (plan : Admissible G S c N draw)
    (rel : Reliable G draw c p.B H) (hx : x ∈ S) (hy : y ∈ S) :
    Covers G (finish G H S p) (2*G.W) x y := by
  by_cases eq : x = y
  · subst x; exact Covers.self
  intro d r
  have a : x ∈ active G S := mem_filter.mpr ⟨hx,y,hy,Ne.symm eq,_,r⟩
  have b : y ∈ active G S := mem_filter.mpr ⟨hy,x,hx,eq,_,r.rev⟩
  let e : ↥(demandsReach G univ) := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,_,r⟩⟩
  let D := demandTrip G univ e
  have l : limit D ≤ d + 2*G.W := Nat.add_le_add_right (D.shortest d r) _
  have h : H ⊆ finish G H S p := subset_union_left
  by_cases m : Within G H D.x D.y (limit D)
  · obtain ⟨t,tle,w⟩ := m
    exact ⟨_,w.mono h,tle.trans l⟩
  obtain ⟨j,hj,sz⟩ := thick plan rel (D := D) m hx hy
  have mem : region H D (scale j) ∈ tasks G H p.B (scale j) :=
    mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_attach ..,rfl⟩,sz⟩
  obtain ⟨z,hz,hc⟩ := (choose_hubs G H p.pos p.sq (scale j)
    (by unfold scale; positivity)).choose_spec.2 _ mem
  obtain ⟨i,live,cheap⟩ := (mem_filter.mp hc).2
  have sub : attachAll G H (active G S) (hubsAt G H p j) (scale j) ⊆ finish G H S p :=
    fun _ he => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,he⟩)
  obtain ⟨⟨i1,i2⟩,j1,j2⟩ := live.window
  unfold total left right at cheap
  obtain ⟨u,hu,q⟩ := route h sub (x := D.x) a hz live.left i1 i2 (by omega)
  obtain ⟨v,hv,w⟩ := route h sub (x := D.y) b hz live.right j1 j2 (by omega)
  have := live.time
  exact ⟨u+v,q.append w.rev,by omega⟩

end
end MLWAS.Repair
