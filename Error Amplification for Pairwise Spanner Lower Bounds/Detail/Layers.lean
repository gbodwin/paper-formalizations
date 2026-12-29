import Extension.Missing
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace Detail
noncomputable section
variable {V : Type} {k : ℕ} {T : Finset V} {G : SimpleGraph V}

lemma representation (i : Fin k) (a : Node T k) (ha : (lay T k).level a = i.val*k) :
    ∃ c : Context T i, a = copy i c ((lay T k).x a i) := by
  obtain ⟨w,hw⟩ := a
  rcases hw with ⟨j,c,x,rfl⟩|⟨d,z,rfl⟩
  · have e : j.val*k = i.val*k := ha
    have eq := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) e)
    subst j
    refine ⟨c,?_⟩
    change copy i c x = copy i c ((lay T k).x (copy i c x) i)
    rw [copy_x]
  · refine ⟨fun j => z j.val,node_ext ha ?_⟩
    intro j
    by_cases h : j = i
    · subst j; rw [copy_x]
    · rw [copy_off _ _ _ _ h]; rfl

lemma unique_copy (i : Fin k) {c d : Context T i} {x y : V}
    (h : copy i c x = copy i d y) : c = d ∧ x = y := by
  constructor
  · funext j
    apply Subtype.ext
    simpa only [copy_off _ _ _ _ j.property] using congrArg (fun a => (lay T k).x a j.val) h
  · simpa only [copy_x] using congrArg (fun a => (lay T k).x a i) h

theorem induced (i : Fin k) (c : Context T i) (x y : V) :
    (graph G T k).Adj (copy i c x) (copy i c y) ↔ G.Adj x y := by
  refine ⟨?_,copy_adj _ _⟩
  intro h
  rcases step h with ⟨e,_⟩|⟨j,hl,_,_,a⟩
  · exact (h.ne (node_ext rfl (congrFun e))).elim
  · have eq := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt)
      (show i.val*k = j.val*k from hl))
    subst j
    simpa only [copy_x] using a

variable [Fintype V]
theorem nodes_exact (i : Fin k) :
    (univ.filter fun a : Node T k => (lay T k).level a = i.val*k).card =
      T.card^(k-1)*Fintype.card V := by
  let f (z : Context T i × V) := copy i z.1 z.2
  have inj : Function.Injective f := fun _ _ h => Prod.ext (unique_copy i h).1 (unique_copy i h).2
  have eq : (univ.filter fun a : Node T k => (lay T k).level a = i.val*k) = univ.image f := by
    ext a
    constructor
    · intro h
      obtain ⟨c,hc⟩ := representation i a (mem_filter.mp h).2
      exact mem_image.mpr ⟨(c,(lay T k).x a i),mem_univ _,hc.symm⟩
    · intro h
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_prod,context_count]

theorem edges_exact (i : Fin k) :
    ((graph G T k).edgeFinset.filter (Extension.LayerEdge i)).card =
      T.card^(k-1)*G.edgeFinset.card := by
  let f (z : Context T i × Sym2 V) := Sym2.map (copy i z.1) z.2
  have inj : Function.Injective f := by
    rintro ⟨c,e⟩ ⟨d,g⟩ h
    obtain ⟨_,eq,hc⟩ := copied_equal (show Sym2.map (copy i c) e = Sym2.map (copy i d) g from h)
    exact Prod.ext (funext (fun j => hc j.val j.property j.property)) eq
  have eq : (graph G T k).edgeFinset.filter (Extension.LayerEdge i) =
      (univ ×ˢ G.edgeFinset).image f := by
    ext e
    constructor
    · induction e using Sym2.inductionOn with
      | _ x y =>
        intro h
        have adj : (graph G T k).Adj x y := mem_edgeFinset.mp (mem_filter.mp h).1
        have hx := (mem_filter.mp h).2 x (Sym2.mem_mk_left ..)
        have hy := (mem_filter.mp h).2 y (Sym2.mem_mk_right ..)
        obtain ⟨c,ec⟩ := representation i x hx
        obtain ⟨d,ed⟩ := representation i y hy
        rcases step adj with ⟨a,_⟩|⟨j,hl,_,off,a⟩
        · exact (adj.ne (node_ext (hx.trans hy.symm) (congrFun a))).elim
        · have ji := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) (hl.symm.trans hx))
          subst j
          have cd : c = d := by
            funext j
            apply Subtype.ext
            have e₁ := congrArg (fun w => (lay T k).x w j.val) ec
            have e₂ := congrArg (fun w => (lay T k).x w j.val) ed
            simpa only [copy_off _ _ _ _ j.property] using
              e₁.symm.trans ((off j.val j.property).trans e₂)
          subst d
          exact mem_image.mpr ⟨(c,s((lay T k).x x i,(lay T k).x y i)),
            mem_product.mpr ⟨mem_univ _,mem_edgeFinset.mpr a⟩,congrArg₂ Sym2.mk ec.symm ed.symm⟩
    · intro h
      obtain ⟨⟨c,g⟩,hg,rfl⟩ := mem_image.mp h
      induction g using Sym2.inductionOn with
      | _ x y =>
        have adj : G.Adj x y := mem_edgeFinset.mp (mem_product.mp hg).2
        refine mem_filter.mpr ⟨mem_edgeFinset.mpr (copy_adj i c adj),?_⟩
        intro z hz
        change z ∈ s(copy i c x,copy i c y) at hz
        rcases Sym2.mem_iff.mp hz with rfl|rfl <;> rfl
  rw [eq,card_image_of_injective _ inj,card_product,card_univ,context_count]
end
end Detail
