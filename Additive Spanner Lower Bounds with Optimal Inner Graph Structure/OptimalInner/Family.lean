import OptimalInner.Grid
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic

/-! The pruned graph and finite label family on pages 10–12.
All dimensions and counts are explicit. -/
namespace OptimalInner.Outer

abbrev Label := Vertex × ℤ × ℤ
abbrev Arc := Vertex × ℤ

def copy (b : Bool) (p : ℤ × ℤ × ℤ) : Vertex := ⟨b,p.1,p.2.1,p.2.2⟩

def region (b : Bool) (a h : ℤ) : Finset Vertex :=
  ((Finset.Icc 1 a) ×ˢ ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 h))).image (copy b)

def vertices (a r : ℤ) := region false a (a*r) ∪ region true a (a*r)
def starts (a r : ℤ) := region false a (r^2 / 8)
def smallStarts (a r : ℤ) := starts (a/4) r

variable {a r : ℤ} {p : Vertex} {b : Bool} {h : ℤ}

theorem region_iff : p ∈ region b a h ↔
    p.side = b ∧ 1 ≤ p.x ∧ p.x ≤ a ∧ 1 ≤ p.y ∧ p.y ≤ a ∧ 1 ≤ p.z ∧ p.z ≤ h := by
  rcases p with ⟨s,x,y,z⟩
  simp [region, copy, Finset.mem_product, and_assoc, eq_comm]
  tauto

theorem region_card (b : Bool) (a h : ℤ) :
    (region b a h).card = a.toNat * (a.toNat * h.toNat) := by
  have hi : Function.Injective (copy b) := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ e
    simpa [copy] using e
  rw [region, Finset.card_image_of_injective _ hi, Finset.card_product, Finset.card_product]
  simp [Int.card_Icc]

theorem vertex_iff : p ∈ vertices a r ↔ InBox a r p := by
  rw [vertices, Finset.mem_union, region_iff, region_iff]
  cases p.side <;> simp [InBox]

theorem vertex_count (a r : ℤ) :
    (vertices a r).card = 2 * (a.toNat * (a.toNat * (a*r).toNat)) := by
  have hd : Disjoint (region false a (a*r)) (region true a (a*r)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Bool.false_ne_true ((region_iff.mp hp).1.symm.trans (region_iff.mp hq).1)
  rw [vertices, Finset.card_union_of_disjoint hd, region_card, region_card, two_mul]

theorem start_info (hr : 0 < r) (ha : 8*r ≤ a) (hp : p ∈ starts a r) :
    Slab r p ∧ InBox a r p := by
  obtain ⟨e,hx,hx',hy,hy',hz,hz'⟩ := region_iff.mp hp
  have hz'' : 8*p.z ≤ r^2 := by omega
  refine ⟨⟨e,hz,hz''⟩,hx,hx',hy,hy',hz,?_⟩
  nlinarith

def atV (d : Label) := track d.2.1 d.2.2 d.1
noncomputable def steps (a r : ℤ) (d : Label) := 2*pairs a r d.2.1 d.2.2 d.1
def arc (d : Label) (i : ℕ) : Arc :=
  (atV d i, coord d.2.1 d.2.2 (atV d i).side)

def Valid (r : ℤ) (D : Finset (ℤ × ℤ)) :=
  ∀ z ∈ D, allowed r z.1 ∧ allowed r z.2

noncomputable def family (a r : ℤ) (D : Finset (ℤ × ℤ)) :=
  ((starts a r) ×ˢ D).filter (fun d => a ≤ 4*r*(steps a r d : ℤ))

noncomputable def arcs (a r : ℤ) (D : Finset (ℤ × ℤ)) :=
  (family a r D).biUnion (fun d => (Finset.range (steps a r d)).image (arc d))

variable {D : Finset (ℤ × ℤ)} {d : Label}

theorem family_iff : d ∈ family a r D ↔
    (d.1 ∈ starts a r ∧ d.2 ∈ D) ∧ a ≤ 4*r*(steps a r d : ℤ) := by
  rw [family, Finset.mem_filter, Finset.mem_product]

theorem family_bounds (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D) :
    (a/4).toNat * ((a/4).toNat * (r^2/8).toNat) * D.card ≤ (family a r D).card ∧
    (family a r D).card ≤ a.toNat * (a.toNat * (r^2/8).toNat) * D.card := by
  have low : smallStarts a r ×ˢ D ⊆ family a r D := by
    intro d hmem
    obtain ⟨hp,hz⟩ := Finset.mem_product.mp hmem
    obtain ⟨side,x₁,x₂,y₁,y₂,z₁,z₂⟩ := region_iff.mp hp
    have hst : d.1 ∈ starts a r := region_iff.mpr
      ⟨side,x₁,by omega,y₁,by omega,z₁,z₂⟩
    have hb := (start_info hr ha hst).2
    refine family_iff.mpr ⟨⟨hst,hz⟩,?_⟩
    rw [steps, Nat.cast_mul, Nat.cast_ofNat]
    exact survives hr ha (hd _ hz).1 (hd _ hz).2 hb (by omega) (by omega) (by omega)
  have up : family a r D ⊆ starts a r ×ˢ D := Finset.filter_subset _ _
  have hl := Finset.card_le_card low
  have hu := Finset.card_le_card up
  rw [Finset.card_product, smallStarts, starts, region_card] at hl
  rw [Finset.card_product, starts, region_card] at hu
  exact ⟨hl,hu⟩

theorem arc_iff {e : Arc} : e ∈ arcs a r D ↔
    ∃ d ∈ family a r D, ∃ i < steps a r d, arc d i = e := by
  simp only [arcs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

/-- Retain exactly the arcs on surviving critical paths and allow either
orientation in a walk. -/
def Edge (a r : ℤ) (D : Finset (ℤ × ℤ)) (p q : Vertex) : Prop :=
  (∃ w, (p,w) ∈ arcs a r D ∧ q = advance p w) ∨
  (∃ w, (q,w) ∈ arcs a r D ∧ p = advance q w)

theorem arc_info (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D)
    {e : Arc} (he : e ∈ arcs a r D) :
    e.1 ∈ vertices a r ∧ advance e.1 e.2 ∈ vertices a r ∧ allowed r e.2 := by
  obtain ⟨d,h,i,hi,rfl⟩ := arc_iff.mp he
  obtain ⟨⟨hp,hxy⟩,-⟩ := family_iff.mp h
  obtain ⟨hx,hy⟩ := hd _ hxy
  have hb := (start_info hr ha hp).2
  exact ⟨vertex_iff.mpr (track_in_box hr hx hy hb hi.le),
    vertex_iff.mpr (track_in_box hr hx hy hb (i := i+1) hi),coord_ok hx hy _⟩

theorem retained (h : d ∈ family a r D) {i : ℕ} (hi : i < steps a r d) :
    Edge a r D (atV d i) (atV d (i+1)) :=
  Or.inl ⟨_,arc_iff.mpr ⟨d,h,i,hi,rfl⟩,rfl⟩

theorem retained_shortest (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D)
    (h : d ∈ family a r D) {m : ℕ} (π : ℕ → Vertex)
    (walk : ∀ i < m, Edge a r D (π i) (π (i+1))) (start : π 0 = d.1)
    (stop : π m = atV d (steps a r d)) (short : m ≤ steps a r d) :
    m = steps a r d ∧ ∀ i ≤ m, π i = atV d i := by
  obtain ⟨hx,hy⟩ := hd _ (family_iff.mp h).1.2
  have hw : Walk r π m := by
    intro i hi
    rcases walk i hi with ⟨w,he,e⟩ | ⟨w,he,e⟩
    · exact ⟨w,(arc_info hr ha hd he).2.2,Or.inl e⟩
    · exact ⟨w,(arc_info hr ha hd he).2.2,Or.inr e⟩
  obtain ⟨eq,eq'⟩ := unique_shortest hr hx hy hw start stop short
  exact ⟨eq, fun i hi => eq' i (hi.trans short)⟩

end OptimalInner.Outer
