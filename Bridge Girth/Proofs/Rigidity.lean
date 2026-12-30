import Extend
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

def priced (E : Edge P V) (B : P × V → Nat) : Graph V :=
  fun x y c => ∃ q, NextEdge E q x y ∧ c = price B q x y

/-- First-step characterization of unique consecutive geodesics.
The first edge of every competitive nonempty trip must be the next
edge on the prescribed row. The requirement covers all subintervals. -/
def Realizes (E : Edge P V) (B : P × V → Nat) :=
  increasing E B ∧ ∀ ⦃r q x z y d m⦄, E r x y → NextEdge E q x z →
    Trip (priced E B) z y d m → price B q x z + d ≤ price B r x y → q=r

theorem fullPath (D : Data E s ps vs) (up : increasing E B)
    (e : E r x y) (bound : ix E s r y ≤ ix E s r x+k) :
    ∃ m, Trip (fun x y c => NextEdge E r x y ∧ c = price B r x y)
      x y (price B r x y) m := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases split : ∃ z, E r x z ∧ E r z y
    · obtain ⟨z,h,g⟩ := split
      have l := D.rise h
      have t := D.rise g
      obtain ⟨i,u⟩ := ih (ix E s r z-ix E s r x) (by omega) h (by omega)
      obtain ⟨j,v⟩ := ih (ix E s r y-ix E s r z) (by omega) g (by omega)
      have a := orderedCost D up h (k := ix E s r z) (by omega)
      have b := orderedCost D up g (k := ix E s r y) (by omega)
      have eq : price B r x y = price B r x z + price B r z y := by unfold price; omega
      rw [eq]; exact ⟨_,append u v⟩
    exact ⟨1,.go (c := price B r x y) ⟨⟨e,split⟩,rfl⟩ (.stay _)⟩

theorem entire (D : Data E s ps vs) (good : Realizes E B)
    (e : E r x y) (t : Trip (priced E B) x y c m) (le : c ≤ price B r x y) :
    c = price B r x y ∧ ix E s r x + m = ix E s r y ∧
    Trip (fun x y c => NextEdge E r x y ∧ c = price B r x y) x y c m := by
  induction t with
  | stay => exact False.elim (D.sys.irr e)
  | @go x z y a d l arc path ih =>
    obtain ⟨q,h,rfl⟩ := arc
    have eq := good.2 e h path le; subst q
    by_cases same : z=y
    · subst z
      have len : l = 0 := by
        cases path with
        | stay => rfl
        | go g _ =>
          obtain ⟨_,a,rfl⟩ := g
          have := good.1 a
          unfold price at le; omega
      subst l; cases path
      exact ⟨rfl,(unit D h).symm,.go ⟨h,rfl⟩ (.stay _)⟩
    have zt := (D.sys.total (D.sys.support h.1).2 (D.sys.support e).2 same).resolve_right
      (fun a => h.2 ⟨y,e,a⟩)
    have a := good.1 h
    have b := orderedCost D good.1 zt (k := ix E s r y) (by omega)
    have val : price B r x y = price B r x z + price B r z y := by unfold price; omega
    obtain ⟨eq,len,trip⟩ := ih zt (by omega)
    have := unit D h
    exact ⟨by omega,by omega,.go ⟨h,rfl⟩ trip⟩

theorem includeTrip (t : Trip (outside E B r) x y c m) : Trip (priced E B) x y c m := by
  induction t with
  | stay => exact .stay _
  | go h _ ih =>
    obtain ⟨q,_,g,eq⟩ := h
    exact .go ⟨q,g,eq⟩ ih

theorem necessary (D : Data E s ps vs) (good : Realizes E B) (n : Nat) :
    TestPrices E B n := by
  refine ⟨good.1,?_⟩
  intro r x y c m e _ trip
  cases trip with
  | stay => exact False.elim (D.sys.irr e)
  | go g t =>
    obtain ⟨q,ne,h,rfl⟩ := g
    apply Nat.lt_of_not_ge; intro le
    exact ne (good.2 e h (includeTrip t) (by unfold price at *; omega))

end Bridge.Clean.Hop.Cone
