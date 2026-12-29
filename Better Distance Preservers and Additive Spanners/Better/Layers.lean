import Better.Schemes
namespace Better.Layers

abbrev Point (l : ℕ) (W : Type) := Fin (l+1) × W

variable {l : ℕ} {W : Type}

/-- A line through two points in different layers is uniquely determined
by any two of its points in different layers. -/
structure Lines (l : ℕ) (W : Type) where
  line : Point l W → Point l W → Fin (l+1) → W
  left : ∀ x y, x.1 ≠ y.1 → line x y x.1 = x.2
  right : ∀ x y, x.1 ≠ y.1 → line x y y.1 = y.2
  unique : ∀ x y a b, x.1 ≠ y.1 → a.1 ≠ b.1 →
    line x y a.1 = a.2 → line x y b.1 = b.2 → line a b = line x y

def graph (l : ℕ) (W : Type) : SimpleGraph (Point l W) where
  Adj x y := x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by omega⟩

def center (hl : 0 < l) (d : W) (i : Fin (l+1)) : Point l W :=
  (if i.val = 0 then ⟨1,by omega⟩ else ⟨i.val-1,by omega⟩,d)

def layer (l i : ℕ) : Fin (l+1) := ⟨min i l, by omega⟩

def rule (hl : 0 < l) (d : W) (L : Lines l W) (x y : Point l W) (k : ℕ) : Point l W :=
  if x.1 = y.1 then center hl d x.1
  else
    let i := layer l (if x.1.val < y.1.val then x.1.val+k else x.1.val-k)
    (i,L.line x y i)

variable [Fintype W]

theorem advance {x y : Point l W} {n : ℕ} (w : Walk (arcs (graph l W)) x y n) :
    y.1.val ≤ x.1.val + n ∧ x.1.val ≤ y.1.val + n := by
  have r (i : ℕ) (h : i ≤ n) :
      (w.atV i).1.val ≤ x.1.val + i ∧ x.1.val ≤ (w.atV i).1.val + i := by
    induction i with
    | zero => simp [w.first]
    | succ i ih =>
      have step := mem_arcs.mp (w.step i h)
      change _ + 1 = _ ∨ _ + 1 = _ at step
      have := ih (by omega)
      omega
  have := r n le_rfl
  rwa [w.last] at this

def ascend (L : Lines l W) (x y : Point l W) (lt : x.1.val < y.1.val) :
    Walk (arcs (graph l W)) x y (y.1.val-x.1.val) where
  atV k := (layer l (x.1.val+k),L.line x y (layer l (x.1.val+k)))
  first := by
    rw [show layer l (x.1.val+0) = x.1 by apply Fin.ext; simp only [layer]; omega]
    exact Prod.ext rfl (L.left x y (by omega))
  last := by
    rw [show layer l (x.1.val+(y.1.val-x.1.val)) = y.1 by apply Fin.ext; simp only [layer]; omega]
    exact Prod.ext rfl (L.right x y (by omega))
  step := by
    intro i h
    apply mem_arcs.mpr
    left
    simp only [layer]
    omega

theorem asc_canonical (hl : 0 < l) (d : W) (L : Lines l W) (x y : Point l W)
    (lt : x.1.val < y.1.val) : Canonical (rule hl d L) (ascend L x y lt) := by
  intro i k j ik kj hj
  let w := ascend L x y lt
  have val (r : ℕ) (hr : r ≤ j) : (w.atV r).1.val = x.1.val + r := by
    simp only [w,ascend,layer]
    omega
  have vi := val i (by omega)
  have vj := val j le_rfl
  have vk := val k kj.le
  have inc : (w.atV i).1.val < (w.atV j).1.val := by omega
  have ne : (w.atV i).1 ≠ (w.atV j).1 := by omega
  have f := L.unique x y (w.atV i) (w.atV j) (by omega) ne rfl rfl
  have g := L.unique x y (w.atV j) (w.atV i) (by omega) ne.symm rfl rfl
  change w.atV k = rule hl d L (w.atV i) (w.atV j) (k-i) ∧
    w.atV k = rule hl d L (w.atV j) (w.atV i) (j-k)
  simp only [rule,ite_eq_right ne,ite_eq_right ne.symm,ite_eq_left inc,
    ite_eq_right (not_lt.mpr inc.le), f,g]
  rw [show layer l ((w.atV i).1.val+(k-i)) = (w.atV k).1 by
        apply Fin.ext; simp only [layer]; omega,
      show layer l ((w.atV j).1.val-(j-k)) = (w.atV k).1 by
        apply Fin.ext; simp only [layer]; omega]
  exact ⟨rfl,rfl⟩

theorem route_exists (hl : 0 < l) (d : W) (L : Lines l W) (x y : Point l W) :
    ∃ r : Route (arcs (graph l W)) (arcs (graph l W)) (x,y),
      Canonical (rule hl d L) r.w := by
  rcases lt_trichotomy x.1.val y.1.val with lt|eq|gt
  · refine ⟨⟨_,ascend L x y lt,?_⟩,asc_canonical hl d L x y lt⟩
    intro n u
    have := advance (x := x) (y := y) u
    omega
  · by_cases xy : x = y
    · subst y
      refine ⟨⟨0,⟨fun _ => x,rfl,rfl,by intro i h; omega⟩,fun _ _ => Nat.zero_le _⟩,?_⟩
      intro i k j a b c
      change j ≤ 0 at c
      omega
    let c := center hl d x.1
    have e : (graph l W).Adj x c := by
      change x.1.val+1 = c.1.val ∨ c.1.val+1 = x.1.val
      simp only [c,center]
      split <;> simp only <;> omega
    have f : (graph l W).Adj y c := by
      change y.1.val+1 = c.1.val ∨ c.1.val+1 = y.1.val
      rw [← eq]
      exact e
    let w := (Walk.one (mem_arcs.mpr e)).join (Walk.one (mem_arcs.mpr f.symm))
    have sh : Short (arcs (graph l W)) x y 2 := by
      intro m u
      by_contra! lt
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
      · exact xy (u.first.symm.trans u.last)
      · have h := mem_arcs.mp (u.step 0 (by decide))
        rw [u.first,u.last] at h
        change x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val at h
        omega
    refine ⟨⟨2,w,sh⟩,?_⟩
    intro i k j a b h
    change j ≤ 2 at h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 2 := by omega
    obtain rfl : k = 1 := by omega
    change c = rule hl d L x y _ ∧ c = rule hl d L y x _
    have ex := Fin.ext eq
    simp only [rule,ite_eq_left ex,ite_eq_left ex.symm]
    exact ⟨rfl,congrArg (center hl d) ex⟩
  · have sy : Symm (arcs (graph l W)) := fun _ _ e => mem_arcs.mpr (mem_arcs.mp e).symm
    refine ⟨⟨_,(ascend L y x gt).rev sy,?_⟩,(asc_canonical hl d L y x gt).reverse sy⟩
    intro n u
    have := advance (x := x) (y := y) u
    omega
end Better.Layers
