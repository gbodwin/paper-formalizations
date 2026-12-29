import UniqueShortestPaths.Edges

/-! The open edge intervals embed, with no identifications between
parallel edges. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

open scoped unitInterval

theorem embedded_part {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : C(X,Y)) (A : Set X) (ho : IsOpen A)
    (h : ∀ x ∈ A, ∀ y, f x = f y → x = y) :
    IsEmbedding (fun x : A => f x.val) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (f.continuous.comp continuous_subtype_val)) ?_⟩,
    fun x y e => Subtype.ext (h _ x.property _ e)⟩
  intro U hu
  apply isOpen_induced_iff.mpr
  refine ⟨(f '' (Subtype.val '' U)ᶜ)ᶜ,
    (f.continuous.isClosedMap _ (ho.isOpenMap_subtype_val _ hu).isClosed_compl).isOpen_compl,?_⟩
  ext x
  constructor
  · intro he
    by_contra hn
    apply he
    refine ⟨x.val,?_,rfl⟩
    rintro ⟨y,hy,hxy⟩
    exact hn ((Subtype.ext hxy : y = x) ▸ hy)
  rintro hx ⟨y,hy,he⟩
  exact hy ⟨x,hx,h _ x.property _ he.symm⟩

variable (b : Pairing P Q)
def edgeId : Both P Q → Dart P := Sum.elim id b.glue.symm

theorem keep_edge {x y : Flag P Q} {r : I} (hr : 0 < r.val)
    (h : b.scheme.Reach (Surface.Scheme.zeroes (sidePt r)) x y) :
    b.edgeId x.1 = b.edgeId y.1 ∧ (r.val = 1 ∨ x.2 = y.2) := by
  induction h with
  | rel x _ e =>
    obtain ⟨j,hj,rfl⟩ := e
    have he := (Finset.mem_filter.mp hj).2
    change b.edgeId _ = b.edgeId (b.adjacent j x).1 ∧ (_ ∨ _ = (b.adjacent j x).2)
    fin_cases j
    · rcases x with ⟨d|d,t⟩ <;> simp [adjacent,mate,edgeId]
    · change (sidePt r).val 1 = 0 at he
      rw [side_one] at he
      exact (hr.ne' he).elim
    change (sidePt r).val 2 = 0 at he
    rw [side_two] at he
    exact ⟨rfl,.inl (sub_eq_zero.mp he).symm⟩
  | refl => exact ⟨rfl,.inr rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.imp_right Eq.symm⟩
  | trans _ _ _ _ _ ih ik =>
    exact ⟨ih.1.trans ik.1,ih.2.elim .inl (fun e => ik.2.imp_right e.trans)⟩

theorem edge_unique {d e : Both P Q} {z w : Segment} (hz : z ∈ innerSeg)
    (he : b.edge d z = b.edge e w) : b.edgeId d = b.edgeId e ∧ z = w := by
  obtain ⟨t,r,rfl⟩ := signed_full z
  obtain ⟨v,u,rfl⟩ := signed_full w
  rw [edge_eq,edge_eq] at he
  obtain ⟨h,h'⟩ := (b.scheme.put_eq _ _ _ _).mp he
  have er := congrArg (fun w : Tri => w.val 1) h
  simp only [side_one] at er
  obtain rfl : r = u := Subtype.ext er
  obtain ⟨hd,ht⟩ := b.keep_edge ((inner_signed _ _).mp hz) h'
  refine ⟨hd,?_⟩
  change r.val = 1 ∨ t = v at ht
  rcases ht with hr|rfl
  · apply Subtype.ext
    cases t <;> cases v <;> simp [signed,hr]
  rfl

theorem interval (d : Both P Q) : IsEmbedding (fun z : innerSeg => b.edge d z.val) :=
  embedded_part _ _ ((isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const))
    fun _ hz _ he => (b.edge_unique hz he).2

end UniqueShortestPaths.Pairing
