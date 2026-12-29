import Better.Layers

namespace Better.Layers
open Finset
variable {l : ℕ} {W : Type} [Fintype W]

noncomputable def choose (hl : 0 < l) (d : W) (L : Lines l W) :
    Scheme (graph l W) := fun p =>
  if h : p.1.1.val < p.2.1.val then
    ⟨_,ascend L p.1 p.2 h,by
      intro n u
      have := advance u
      omega⟩
  else Classical.choose (route_exists hl d L p.1 p.2)

theorem consistent (hl : 0 < l) (d : W) (L : Lines l W) :
    Consistent (choose hl d L) := by
  apply consistent_of_rule _ (rule hl d L)
  intro p
  unfold choose
  by_cases h : p.1.1.val < p.2.1.val
  · rw [dite_eq_left h]
    exact asc_canonical hl d L _ _ h
  · rw [dite_eq_right h]
    exact Classical.choose_spec (route_exists hl d L p.1 p.2)

def anchors (l : ℕ) (x : W × W) : Point l W × Point l W :=
  ((⟨0,by omega⟩,x.1),(⟨l,by omega⟩,x.2))

def along (L : Lines l W) (x : W × W) (k : ℕ) : Point l W :=
  (layer l k,L.line (anchors l x).1 (anchors l x).2 (layer l k))

omit [Fintype W] in
theorem along_val (L : Lines l W) (x : W × W) {k : ℕ} (h : k ≤ l) :
    (along L x k).1.val = k := min_eq_left h

theorem along_walk (hl : 0 < l) (d : W) (L : Lines l W) (x : W × W) :
    (choose hl d L (anchors l x)).n = l ∧
    ∀ k, (choose hl d L (anchors l x)).w.atV k = along L x k := by
  unfold choose
  rw [dite_eq_left (show (anchors l x).1.1.val < (anchors l x).2.1.val from hl)]
  simp [ascend,along,anchors]

omit [Fintype W] in
theorem anchor_ne (hl : 0 < l) (x : W × W) :
    (anchors l x).1.1 ≠ (anchors l x).2.1 := by
  intro e
  exact hl.ne (congrArg Fin.val e)

omit [Fintype W] in
theorem recover (hl : 0 < l) (L : Lines l W) (x y : W × W) (a b : Point l W)
    (ne : a.1 ≠ b.1)
    (ax : L.line (anchors l x).1 (anchors l x).2 a.1 = a.2)
    (bx : L.line (anchors l x).1 (anchors l x).2 b.1 = b.2)
    (ay : L.line (anchors l y).1 (anchors l y).2 a.1 = a.2)
    (by' : L.line (anchors l y).1 (anchors l y).2 b.1 = b.2) : x = y := by
  have eq := (L.unique _ _ a b (anchor_ne hl x) ne ax bx).symm.trans
    (L.unique _ _ a b (anchor_ne hl y) ne ay by')
  have left := L.left _ _ (anchor_ne hl x)
  have right := L.right _ _ (anchor_ne hl x)
  rw [eq] at left right
  exact Prod.ext (left.symm.trans (L.left _ _ (anchor_ne hl y)))
    (right.symm.trans (L.right _ _ (anchor_ne hl y)))

def piece (L : Lines l W) (z : (W × W) × ℕ) :=
  s(along L z.1 z.2,along L z.1 (z.2+1))

omit [Fintype W] in
theorem no_double_count (hl : 0 < l) (L : Lines l W) (D : Finset (W × W)) :
    Set.InjOn (piece L) ↑(D ×ˢ range l) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
  have hi := mem_range.mp (mem_product.mp hx).2
  have hj := mem_range.mp (mem_product.mp hy).2
  change i < l at hi
  change j < l at hj
  have a := along_val L x hi.le
  have b := along_val L x (show i+1 ≤ l from hi)
  have c := along_val L y hj.le
  have d := along_val L y (show j+1 ≤ l from hj)
  simp only [piece,Sym2.eq_iff] at eq
  rcases eq with ⟨e,f⟩|⟨e,f⟩
  · rw [← e] at c
    have ij : i = j := by omega
    have ne : (along L x i).1 ≠ (along L x (i+1)).1 := by omega
    refine Prod.ext (recover hl L x y _ _ ne rfl rfl ?_ ?_) ij
    · rw [e]; rfl
    · rw [f]; rfl
  · rw [← e] at d
    rw [← f] at c
    omega

/-- Select any feasible number p of demands, retaining up to the full
width squared of corner-to-corner routes. Surplus demands are arbitrary. -/
theorem layered (hl : 0 < l) (d : W) (L : Lines l W) (p : ℕ)
    (hp : p ≤ ((l+1)*Fintype.card W)^2) :
    ∃ (π : Scheme (graph l W)) (P : Finset (Point l W × Point l W)),
      Consistent π ∧ P.card = p ∧
      min p ((Fintype.card W)^2) * l ≤ (overlay π P).ncard := by
  classical
  have size : min p (Fintype.card W ^ 2) ≤ (univ : Finset (W × W)).card := by
    rw [card_univ,Fintype.card_prod,sq]
    apply min_le_right
  obtain ⟨D,_,cd⟩ := exists_subset_card_eq size
  have c1 : (D.image (anchors l)).card ≤ p :=
    card_image_le.trans (cd.le.trans (min_le_left _ _))
  have c2 : p ≤ (univ : Finset (Point l W × Point l W)).card := by
    simpa only [Point,card_univ,Fintype.card_prod,Fintype.card_fin,sq] using hp
  obtain ⟨P,hP,_,cp⟩ := exists_subsuperset_card_eq (subset_univ _) c1 c2
  let π := choose hl d L
  refine ⟨π,P,consistent hl d L,cp,?_⟩
  have sub : (↑((D ×ˢ range l).image (piece L)) : Set _) ⊆ overlay π P := by
    intro e he
    obtain ⟨⟨x,i⟩,h,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hi⟩ := mem_product.mp h
    obtain ⟨len,walk⟩ := along_walk hl d L x
    refine ⟨anchors l x,hP (mem_image_of_mem _ hx),i,?_,?_⟩
    · rw [show (π (anchors l x)).n = l from len]
      exact mem_range.mp hi
    · unfold π
      rw [walk,walk]
      rfl
  have b := Set.ncard_le_ncard sub
  simpa only [Set.ncard_coe_finset,card_image_of_injOn (no_double_count hl L D),
    card_product,card_range,cd] using b
end Better.Layers
