import Hierarchy.StrictBalls
set_option autoImplicit false
namespace Hierarchy.Upper.Boundary
open scoped Classical
open Finset
abbrev Pt := Fin 9
def old : Edges Pt := {(0,1),(1,2),(2,5),(5,6),(7,8),(3,4),(4,7)}
def full : Edges Pt := insert (2,3) (insert (6,7) old)
def bought : Edges Pt := insert (2,3) old
def G : Graph Pt := ⟨arc full,fun h => h.symm,by unfold arc; decide⟩
def E := subgraph G old
def D := subgraph G bought
def A : Set Pt := {0,4,5,8}
def B : Set Pt := {8}
def height (x : Pt) := if x.val ≤ 4 then x.val else x.val-2
def away (x : Pt) := if x.val ≤ 4 then 4-x.val else if x=8 then 2 else 8-x.val
def sep (x : Pt) := if x=3 ∨ x=4 ∨ x=7 ∨ x=8 then 7 else 0

theorem first_ok : Local G E A 1 0 1 := by
  have get (x : Pt) : Access E A 1 x := by
    have h : ∀ a : Pt, a=0 ∨ a=4 ∨ a=5 ∨ a=8 ∨
        arc old a 0 ∨ arc old a 4 ∨ arc old a 5 ∨ arc old a 8 := by unfold arc; decide
    have aux {u v : Pt} (a : v ∈ A) (e : arc old u v) : Access E A 1 u := by
      have g : arc full u v := by
        unfold full arc
        rcases e with e|e <;> simp [e]
      exact ⟨v,a,AdjNear (G := E) ⟨g,e⟩⟩
    rcases h x with rfl|rfl|rfl|rfl|e|e|e|e
    · exact ⟨0,by simp [A],(Near.refl E 0).weaken (by decide)⟩
    · exact ⟨4,by simp [A],(Near.refl E 4).weaken (by decide)⟩
    · exact ⟨5,by simp [A],(Near.refl E 5).weaken (by decide)⟩
    · exact ⟨8,by simp [A],(Near.refl E 8).weaken (by decide)⟩
    all_goals exact aux (by simp [A]) e
  exact fun x y _ _ _ => Or.inr ⟨get x,get y⟩

theorem low {a b : Pt} {m : ℕ} (w : Near G a b m) :
    height b ≤ height a + m ∧ away b ≤ away a + m := by
  obtain ⟨n,p,l⟩ := w
  have h := p.lower height (by change ∀ u v, arc full u v → _; unfold arc; decide)
  have d := p.lower away (by change ∀ u v, arc full u v → _; unfold arc; decide)
  omega

theorem no_three {x y : Pt} (p : (x,y) ∈ pairs G A B) (w : Near D x y 3) :
    Near E x y 3 := by
  obtain ⟨a,b,n,d,f⟩ := Promote.member p
  have hd := w.lift (S := D) (G := G) (fun _ _ h => h.1)
  have g : Near E 0 5 3 := ⟨_,Walk.join (Walk.join
    (Walk.step (x := 0) (y := 1) (by constructor <;> left <;> decide))
    (Walk.step (y := 2) (by constructor <;> left <;> decide)))
    (Walk.step (y := 5) (by constructor <;> left <;> decide)),le_rfl⟩
  have u : Near G 4 8 2 := ⟨_,Walk.join
    (Walk.step (y := 7) (by left; decide)) (Walk.step (by left; decide)),le_rfl⟩
  have v : Near G 5 8 3 := ⟨_,Walk.join (Walk.join
    (Walk.step (y := 6) (by left; decide)) (Walk.step (y := 7) (by left; decide)))
    (Walk.step (by left; decide)),le_rfl⟩
  have dx := low d
  have dy := low d.flip
  have ex := low hd
  have ey := low hd.flip
  change x ∈ A at a
  change y ∈ A at b
  simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  have miss : ¬Near G x 8 n := fun t => f ⟨8,rfl,t⟩
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl
  all_goals first
    | exact (Near.refl _ _).weaken (by decide)
    | exact g
    | exact g.flip
    | exact (miss d).elim
    | exact (miss ((Near.refl G 8).weaken (by omega))).elim
    | skip
  · exact (by decide : ¬height 4 ≤ height 0 + 3) ex.1 |>.elim
  · exact (by decide : ¬height 4 ≤ height 0 + 3) ey.1 |>.elim
  · have j : 3 ≤ 0 + n := dx.2
    exact (miss (u.weaken (by omega))).elim
  · have j : 3 ≤ 0 + n := dy.2
    exact (miss (v.weaken (by omega))).elim

theorem eligible {V : Type} [Fintype V] {H : Graph V} {U T : Set V} {t : Ticket V}
    (h : t ∈ coupons H U T 1) : t.2.1 ∈ pairs H U T := by
  obtain ⟨p,hp,hq⟩ := mem_biUnion.mp (mem_product.mp h).2
  obtain ⟨_,_,e⟩ := mem_image.mp hq
  exact (show p=t.2.1 from congrArg Prod.fst e) ▸ hp

theorem obstruction :
    Local G E A 1 0 1 ∧ B ⊆ A ∧ (0:Pt) ∈ A ∧ (4:Pt) ∈ A ∧
    Shortest G 0 4 4 ∧ ¬Access G B 5 0 ∧ ¬Near E 0 4 6 ∧
    old ⊆ bought ∧ G.adj 2 3 ∧ ¬E.adj 2 3 ∧ Access E A 1 2 ∧
    Near D 0 2 2 ∧ Near D 2 4 2 ∧
    ¬∃ t ∈ score G A B 1 bought \ score G A B 1 old,
      if t.1 then t.2.2 = 2+1 else t.2.2 = 4-2+1 := by
  refine ⟨first_ok,by simp [A,B],by simp [A],by simp [A],?_,?_,?_,
    subset_insert _ _,Or.inl (by decide),?_,⟨5,by simp [A],AdjNear (by constructor <;> left <;> decide)⟩,
    ⟨_,Walk.join (Walk.step (y := 1) (by constructor <;> left <;> decide))
      (Walk.step (by constructor <;> left <;> decide)),le_rfl⟩,
    ⟨_,Walk.join (Walk.step (y := 3) (by constructor <;> left <;> decide))
      (Walk.step (by constructor <;> left <;> decide)),le_rfl⟩,?_⟩
  · refine ⟨Walk.join (Walk.join (Walk.step (y := 1) (by left; decide)) (Walk.step (y := 2) (by left; decide))) (Walk.join (Walk.step (y := 3) (by left; decide)) (Walk.step (by left; decide))),?_⟩
    intro m w
    simpa [height] using (low (a := 0) (b := 4) (m := m) ⟨_,w,le_rfl⟩).1
  · rintro ⟨x,h,w⟩
    have e : x=8 := h
    subst x
    exact (by decide : ¬height 8 ≤ height 0 + 5) (low w).1
  · rintro ⟨n,w,h⟩
    have e := w.lower sep (fun a b t =>
      (show ∀ a b, arc old a b → sep b ≤ sep a + 1 by unfold arc; decide) a b t.2)
    norm_num [sep] at e
    omega
  · exact fun h => (by unfold arc; decide : ¬arc old 2 3) h.2
  · rintro ⟨⟨b,⟨x,y⟩,n⟩,h,g⟩
    have eq : n=3 := by cases b <;> simpa using g
    subst n
    obtain ⟨t,l⟩ := mem_sdiff.mp h
    obtain ⟨c,w⟩ := mem_filter.mp t
    exact l (mem_filter.mpr ⟨c,no_three (eligible c) w⟩)
end Hierarchy.Upper.Boundary
