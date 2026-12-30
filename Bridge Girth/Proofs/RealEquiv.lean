import ScalarRoute
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}
variable {B : P × V → R} {C : P → V → V → R} {v₀ : P × V → Nat}


theorem integral (D : Data E s ps vs) (ok : Realized U E s B C) :
    ∃ v, TestPrices E v vs.length := by
  obtain ⟨v,_,pres⟩ := compress U B s vs.length ok.1
  have up := monotoneScalar D ok pres
  refine ⟨v,up,?_⟩
  intro r x y k m e le t
  obtain ⟨mx,my⟩ := D.sys.support e
  obtain ⟨a,b,d,sa,sb,la,lb,path,eq,sum⟩ := tally D ok up t
  have h := U.translate _ _ (value U B a) (pricey D ok e path)
  rw [U.assoc,U.commute d,eq] at h
  have cmp := pres (a := (r,y)::a) (b := (r,x)::b) (List.cons_subset.mpr ⟨my,sa⟩)
    (List.cons_subset.mpr ⟨mx,sb⟩) (by simp [la,le]) (by simp [lb,le]) h
  simp only [List.map_cons,List.sum_cons] at cmp; omega

theorem scaled (U : Units R) (D : Data E s ps vs) (good : Realizes E v₀) :
    Realized U E s (fun z => amount U (v₀ z+1))
      (fun q x y => amount U (price v₀ q x y)) := by
  refine ⟨fun z _ => lessAmount U (i := 0) (Nat.succ_pos _),?_,?_⟩
  · intro q x y e
    have h := good.1 e
    refine ⟨lessAmount U (i := 0) (by unfold price; omega),?_⟩
    rw [addAmount,show v₀ (q,x)+1 + price v₀ q x y = v₀ (q,y)+1 by unfold price; omega]
  intro r q x z y d m e g ne walk
  have back : ∀ ⦃a b c⦄, pricedBy E (fun q x y => amount U (price v₀ q x y)) a b c →
      embed (domain U) (priced E v₀) a b c := by
    rintro a b c ⟨q,f,rfl⟩; exact ⟨_,⟨q,f,rfl⟩,rfl⟩
  obtain ⟨k,t,eq⟩ := decode walk back
  change d=amount U k at eq
  rw [eq,addAmount,addAmount]
  have lt : price v₀ r x y < price v₀ q x z + k :=
    Nat.lt_of_not_ge (fun le => ne (good.2 e g t le))
  have h := orderedCost D good.1 e (k := ix E s r y) (by omega)
  exact lessAmount U (by unfold price at *; omega)

theorem realEquivalence (D : Data E s ps vs) (U : Units R) :
    (∃ B C, Realized U E s B C) ↔ ¬ Blocked E ps vs := by
  constructor
  · rintro ⟨_,_,g⟩
    exact (exactTest D).mp (integral D g)
  intro clear
  obtain ⟨_,good⟩ := (characterization D).mpr clear
  exact ⟨_,_,scaled U D good⟩

end Bridge.Clean.Hop.Core
