import OnlineReachabilityPreservers.FerryTrace

/-! Each closing edge gives a distinct nonempty pair of disjoint supports. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {n p H : ℕ} {S T E : Finset (Point n p)}
  {u v : Label n p → ℕ} {f : Equiv.Perm (Label n p)} {W : Finset (Label n p)}

theorem Assignment.bundle (plan : Assignment (Touch S) (Touch T) (Along E) H u v f W)
    (sl : S ⊆ E) (tr : T ⊆ E) (apart : Disjoint S T) :
    ∃ F, Packed E S T (H+1) F ∧ F.card = W.card := by
  classical
  let Z := Finset (Fin n) × Finset (Fin p)
  have starts (i : Label n p) (m : i ∈ W) :
      ∃ z : Z, Records f W i z.1 z.2 ∧
        ∃ x ∈ S, ∃ y ∈ T, ∃ l ≤ H+1, Route E l x y z.1 z.2 := by
    obtain ⟨x,hx,h⟩ := (plan.wrap i m).2
    obtain ⟨y,hy,l,len,V,I,r,q⟩ := follow plan tr H (.first m) (Nat.le_add_left ..) (sl hx) h
    exact ⟨(V,I),q,x,hx,y,hy,l,len,r⟩
  choose! z marks route using starts
  have dis (i) (mi : i ∈ W) (j) (mj : j ∈ W) (ne : i ≠ j) :
      Disjoint (z i).1 (z j).1 ∧ Disjoint (z i).2 (z j).2 :=
    ⟨disjoint_left.mpr fun a h k => ne (((marks i mi).1 a h).unique ((marks j mj).1 a k)),
     disjoint_left.mpr fun a h k => ne (((marks i mi).2 a h).unique ((marks j mj).2 a k))⟩
  refine ⟨W.image z,⟨?_,?_⟩,card_image_iff.mpr ?_⟩
  · intro g hg
    obtain ⟨i,mi,rfl⟩ := mem_image.mp hg
    exact route i mi
  · intro a ha b hb ne
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,mj,rfl⟩ := mem_image.mp hb
    exact dis i mi j mj fun h => ne (congrArg z h)
  · intro i mi j mj eq
    by_contra ne
    obtain ⟨a,b⟩ := dis i mi j mj ne
    rw [← eq,disjoint_self] at a b
    obtain ⟨x,hx,y,hy,l,_,r⟩ := route i mi
    rw [show (z i).1 = ∅ from a,show (z i).2 = ∅ from b] at r
    exact disjoint_left.mp apart hx (r.empty.symm ▸ hy)

theorem reduce {d r : ℕ} {F} (h : Packed E S T d F) (enough : r ≤ F.card) :
    ∃ G, Packed E S T d G ∧ G.card = r := by
  obtain ⟨G,sub,eq⟩ := exists_subset_card_eq enough
  exact ⟨G,⟨fun a ha => h.1 a (sub ha),fun _ m _ k => h.2 (sub m) (sub k)⟩,eq⟩

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
