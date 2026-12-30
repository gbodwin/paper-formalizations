import LinearHop
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

def price (B : P × V → Nat) (r : P) (x y : V) := B (r,y) - B (r,x)

def outside (E : Edge P V) (B : P × V → Nat) (r : P) : Graph V :=
  fun x y c => ∃ q, q≠r ∧ NextEdge E q x y ∧ c = price B q x y

def increasing (E : Edge P V) (B : P × V → Nat) :=
  ∀ ⦃r x y⦄, NextEdge E r x y → B (r,x)<B (r,y)

/-- B is a table of cumulative lengths on the rows. Only walks avoiding
the owner label, and only walks up to the vertex budget, need to be tested. -/
def TestPrices (E : Edge P V) (B : P × V → Nat) (n : Nat) :=
  increasing E B ∧ ∀ ⦃r x y c m⦄, E r x y → m ≤ n → Trip (outside E B r) x y c m →
    B (r,y) < B (r,x)+c

def shift (U : P × V → Int) (vs : List V) (t : P × V) :=
  (U t + (total vs (fun y => (-(U (t.1,y))).toNat) : Int)).toNat

theorem shiftRise (U : P × V → Int) (mx : x ∈ vs) (my : y ∈ vs) :
    rise U r x y = (shift U vs (r,y) : Int) - (shift U vs (r,x) : Int) := by
  let L := total vs (fun y => (-(U (r,y))).toNat)
  have h : ∀ a ∈ vs, (shift U vs (r,a):Int) = U (r,a) + L := by
    intro a m
    have b : (-(U (r,a))).toNat ≤ L := Time.Trace.lower (g := fun y => (-(U (r,y))).toNat) m
    exact Int.toNat_of_nonneg (by omega : 0 ≤ U (r,a)+(L:Int))
  rw [h x mx,h y my]; unfold rise; omega

theorem extCost (D : Data E s ps vs) (w : Wins E ps U) (mr : r ∈ ps)
    (g : outside E (shift U vs) r x y c) :
    shift U vs (r,y) < shift U vs (r,x)+c := by
  obtain ⟨q,ne,e,rfl⟩ := g
  obtain ⟨a,b⟩ := D.sys.support e.1
  have mx : x ∈ vs := D.col _ a
  have my : y ∈ vs := D.col _ b
  have lt := (w e).2 r mr (Ne.symm ne)
  rw [shiftRise U mx my,shiftRise U mx my] at lt
  unfold price; omega

theorem sufficient (D : Data E s ps vs) (w : Wins E ps U) (n : Nat) :
    TestPrices E (shift U vs) n := by
  constructor
  · intro r x y e
    obtain ⟨a,b⟩ := D.sys.support e.1
    have p := (w e).1
    rw [shiftRise U (show x ∈ vs from D.col _ a) (show y ∈ vs from D.col _ b)] at p
    omega
  intro r x y c m e _ t
  have mr : r ∈ ps := D.row _ (D.sys.support e).1
  have aux : ∀ ⦃x y c m⦄, Trip (outside E (shift U vs) r) x y c m →
      x=y ∨ shift U vs (r,y)<shift U vs (r,x)+c := by
    intro a b d k u
    induction u with
    | stay => exact .inl rfl
    | go g _ ih =>
      have := extCost D w mr g
      right
      rcases ih with eq|lt
      · subst_vars; omega
      omega
  exact (aux t).resolve_left (by intro h; subst y; exact D.sys.irr e)

theorem orderedCost (D : Data E s ps vs) (up : increasing E B) (e : E r x y)
    (bound : ix E s r y ≤ ix E s r x + k) : B (r,x) < B (r,y) := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases split : ∃ z, E r x z ∧ E r z y
    · obtain ⟨z,h,g⟩ := split
      have l := D.rise h
      have t := D.rise g
      exact Nat.lt_trans (ih (ix E s r z-ix E s r x) (by omega) h (by omega))
        (ih (ix E s r y-ix E s r z) (by omega) g (by omega))
    exact up ⟨e,split⟩

end Bridge.Clean.Hop.Cone
