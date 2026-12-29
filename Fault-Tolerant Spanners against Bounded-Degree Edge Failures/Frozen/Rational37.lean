prelude
import Call37
namespace Twin
open JointCover Host Fabric Flow36

variable {A E V : Type} [DecidableEq A] [DecidableEq E]
    {P : Twin.Plan A E} {xs : List A} {G : List E} {g : A → V × V} {phys : E → V × V}
    {D : A → Rate} {C : E → Rate} {r : Rate} {L : Nat}

def quota (D : A → Rate) (C : E → Rate) : Label A E → Rate
  | .inl k => D k.1
  | .inr b => C b.1

def RationalFit (xs : List A) (G : List E) (D : A → Rate) (C : E → Rate)
    (P : Twin.Plan A E) (r : Rate) :=
  0 < r.den ∧ ∀ u ∈ arcs xs G, 0 < (quota D C u).den ∧
    r.num * (raw xs P u * (quota D C u).den) ≤ (quota D C u).num*r.den

def rationalScale (xs : List A) (G : List E) (D : A → Rate) (C : E → Rate)
    (P : Twin.Plan A E) :=
  best (fun u => (quota D C u).num) (fun u => raw xs P u * (quota D C u).den) (arcs xs G)

theorem rationalBest (hd : ∀ i ∈ xs, 0 < (D i).den) (hc : ∀ e ∈ G, 0 < (C e).den) :
    let b := rationalScale xs G D C P
    RationalFit xs G D C P b ∧
    (0 < score xs P → xs.Nodup → ∀ s, RationalFit xs G D C P s → s.num*b.den ≤ b.num*s.den) := by
  have h := maxRate (fun u => (quota D C u).num) (fun u => raw xs P u * (quota D C u).den) (arcs xs G)
  have hp (u : Label A E) (hu : u ∈ arcs xs G) : 0 < (quota D C u).den := by
    cases u with
    | inl k => exact hd _ (stub_mem.mp hu)
    | inr b => exact hc _ (road_mem.mp hu)
  refine ⟨⟨h.den,fun u hu => ⟨hp u hu,h.feasible u hu⟩⟩,?_⟩
  intro hh nd s hs
  apply optimal h _ (fun i hi => (hs.2 i hi).2)
  let R := fun k => mass (P k) Prod.fst
  have any : ∃ u ∈ arcs xs G, 0 < meter xs R (fun _ => ([] : Table Nat (Edge E))) u :=
    positive hh
  obtain ⟨u,hu,hu'⟩ := any
  cases u with
  | inr b =>
    simp [meter,paired,bill,mconst] at hu'
  | inl k =>
    refine ⟨.inl k,hu,Nat.mul_pos ?_ (hp _ hu)⟩
    rw [stub_use nd (stub_mem.mp hu)]
    exact hu'

theorem rationalForward {F : A → Bag E} (nd : xs.Nodup)
    (hr : 0 < r.den)
    (req : ∀ a ∈ xs, 0 < (D a).den ∧
      r.num * (mass (F a) Prod.fst * (D a).den) = (D a).num * r.den)
    (capOK : ∀ e ∈ G, 0 < (C e).den ∧
      r.num * (mass xs (fun a => mass (F a) (fun z => z.1 * uses e z.2)) * (C e).den) ≤
        (C e).num*r.den) : RationalFit xs G D C (mirror F) r := by
  refine ⟨hr,?_⟩
  rintro (⟨a,d⟩|⟨e,d⟩) hu
  · have ha : a ∈ xs := stub_mem.mp hu
    rw [stub_use nd ha,copied]
    exact ⟨(req a ha).1,Nat.le_of_eq (req a ha).2⟩
  · rw [road_use,copiedLoad]
    exact capOK e (road_mem.mp hu)

theorem rationalBack [DecidableEq V] (nd : xs.Nodup) (legal : Legal g phys xs G L P)
    (h : RationalFit xs G D C P r) :
    (∀ a ∈ xs, units P r.num a * (D a).den ≤ (D a).num*(2*r.den)) ∧
    (∀ e ∈ G, mass xs (fun a => bill (backflow g phys L P r.num a) (fun _ => cost e)) *
      (C e).den ≤ (C e).num*(2*r.den)) := by
  constructor
  · intro a ha
    have bound (d : Bool) : r.num * (mass (P (a,d)) Prod.fst * (D a).den) ≤ (D a).num*r.den := by
      have hu := (h.2 (.inl (a,d)) (stub_mem.mpr ha)).2
      rw [stub_use nd ha] at hu
      exact hu
    rw [units,weight,Nat.mul_assoc,Nat.add_mul,Nat.mul_add,Nat.two_mul,Nat.mul_add]
    exact Nat.add_le_add (bound false) (bound true)
  · intro e he
    have bound (d : Bool) : r.num*(traffic xs P (e,d)*(C e).den) ≤ (C e).num*r.den := by
      have hu := (h.2 (.inr (e,d)) (road_mem.mpr he)).2
      rw [road_use] at hu
      exact hu
    rw [list_congr (g := fun a => r.num*activity P e a)
      (fun _ ha => (folded legal ha r.num).2.2 e),Tickets.leftScale,pooled,Nat.mul_assoc,
      Nat.add_mul,Nat.mul_add,Nat.two_mul,Nat.mul_add]
    exact Nat.add_le_add (bound false) (bound true)
end Twin
