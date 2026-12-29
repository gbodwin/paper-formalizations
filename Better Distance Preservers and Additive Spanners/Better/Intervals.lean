import Better.Shortcut
namespace Better.Balls
open Finset
namespace Intervals

abbrev Vertex (l : ℕ) := Layers.Point l Unit
abbrev path (l : ℕ) := Layers.graph l Unit

theorem limited {l : ℕ} (x z : Vertex l) {a : ℕ} (le : (path l).edist x z ≤ a) :
    z.1.val ≤ x.1.val+a ∧ x.1.val ≤ z.1.val+a := by
  obtain ⟨m,eq,b⟩ := ENat.le_natCast_iff.mp le
  obtain ⟨w⟩ := walk_of_edist eq
  obtain ⟨u,v⟩ := Layers.advance w
  omega

theorem within {l : ℕ} (x y z : Vertex l) {a : ℕ} (finish : y.1.val = x.1.val+a)
    (dist : (path l).edist x y = a) (via : Via (path l) z x y) :
    x.1.val ≤ z.1.val ∧ z.1.val ≤ x.1.val+a := by
  unfold Via at via
  rw [dist] at via
  have left := limited x z ((le_self_add : (path l).edist x z ≤
    (path l).edist x z + (path l).edist z y).trans via.le)
  have right := limited z y ((le_self_add : (path l).edist z y ≤
    (path l).edist z y + (path l).edist x z).trans ((add_comm _ _).le.trans via.le))
  omega

theorem path_size (l : ℕ) : (path l).edgeSet.ncard ≤ Fintype.card (Vertex l) := by
  let f := fun x : Vertex l => s(x,(Layers.layer l (x.1.val+1),()))
  have cov : (path l).edgeSet ⊆ f '' Set.univ := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      rcases ((path l).mem_edgeSet.mp h) with h|h
      · refine ⟨x,Set.mem_univ _,?_⟩
        have eq : (Layers.layer l (x.1.val+1),()) = y :=
          Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) (Subsingleton.elim _ _)
        unfold f; rw [eq]
      · refine ⟨y,Set.mem_univ _,?_⟩
        have eq : (Layers.layer l (y.1.val+1),()) = x :=
          Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) (Subsingleton.elim _ _)
        unfold f; rw [eq,Sym2.eq_swap]
  simpa using (Set.ncard_le_ncard cov).trans Set.ncard_image_le

/-- All source indices are distinct. A hub can intercept at most a+1
requests of length a, because its index and the offset recover the source. -/
theorem intercept {l a : ℕ} (P R : Finset (Vertex l × Vertex l)) (S : Finset (Vertex l))
    (span : ∀ q ∈ P, q.2.1.val = q.1.1.val + a ∧ (path l).edist q.1 q.2 = a)
    (hit : ∀ q ∈ P, q ∉ R → ∃ z ∈ S, Via (path l) z q.1 q.2) :
    P.card ≤ R.card + S.card*(a+1) := by
  classical
  let F := fun h : Vertex l × ℕ => ((Layers.layer l (h.1.1.val-h.2),()),
    (Layers.layer l (h.1.1.val-h.2+a),()))
  have cov : P ⊆ R ∪ (S ×ˢ range (a+1)).image F := by
    intro q hq
    by_cases r : q ∈ R
    · exact mem_union_left _ r
    obtain ⟨z,hz,v⟩ := hit q hq r
    obtain ⟨e,d⟩ := span q hq
    obtain ⟨lo,hi⟩ := within _ _ _ e d v
    apply mem_union_right
    refine mem_image.mpr ⟨(z,z.1.val-q.1.1.val),mem_product.mpr
      ⟨hz,mem_range.mpr (by omega)⟩,?_⟩
    exact Prod.ext (Prod.ext (Fin.ext (by simp only [F,Layers.layer]; omega)) (Subsingleton.elim _ _))
      (Prod.ext (Fin.ext (by simp only [F,Layers.layer]; omega)) (Subsingleton.elim _ _))
  exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans (by rw [card_product,card_range])) _))

theorem shifted (l p a : ℕ) (ha : 0 < a) (size : p+a ≤ l+1) :
    ∃ P : Finset (Vertex l × Vertex l), P.card = p ∧
      ∀ q ∈ P, q.2.1.val = q.1.1.val + a ∧ (path l).edist q.1 q.2 = a := by
  let f := fun i => ((Layers.layer l i,()),(Layers.layer l (i+a),()))
  refine ⟨(range p).image f,?_,?_⟩
  · have inj : Set.InjOn f ↑(range p) := by
      intro i hi j hj eq
      have e := congrArg (fun q => q.1.1.val) eq
      simp only [f,Layers.layer] at e
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    rw [card_image_of_injOn inj,card_range]
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have := mem_range.mp hi
  have e : (f i).2.1.val = (f i).1.1.val + a := by simp only [f,Layers.layer]; omega
  refine ⟨e,?_⟩
  rw [Layers.forward_distance (Layers.thin l) _ _ (by omega)]
  rw [e,Nat.add_sub_cancel_left]
end Intervals
end Better.Balls
