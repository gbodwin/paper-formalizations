import Bridge4
import Packing
import ChainLoad
namespace BH.Source
open BH.Sample Finset
open Classical

inductive Trip {V : Type} (G : Network V) : V → V → ℝ → ℕ → Prop where
  | nil (x) : Trip G x x 0 0
  | cons {x y z a b m} : G x y a → Trip G y z b m → Trip G x z (a+b) (m+1)

variable {V : Type} {G : Network V} {x y z : V} {m : ℕ} {c : ℝ}

theorem trip_route (p : Trip G x y c m) : ∃ l, Route G x y c l ∧ l.length = m := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons e _ ih => obtain ⟨_,r,rfl⟩ := ih; exact ⟨_,.cons e r,rfl⟩

theorem route_trip {l} (p : Route G x y c l) : Trip G x y c l.length := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

theorem trip_directed (p : Trip G x y c m) : Directed (supportNet G) x y m := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨_,e⟩ ih

def ZeroNet (G : Network V) := ∀ ⦃u v w⦄, G u v w → w = 0

theorem directed_trip (zero : ZeroNet G) (p : Directed (supportNet G) x y m) :
    Trip G x y 0 m := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    obtain ⟨w,h⟩ := e
    have eq := zero h
    subst w
    simpa using Trip.cons h ih

def Least (G : Network V) (x y : V) (c : ℝ) :=
  (∃ m, Trip G x y c m) ∧ ∀ d m, Trip G x y d m → c ≤ d

theorem least_iff : Least G x y c ↔ MinCost G x y c := by
  constructor
  · rintro ⟨⟨_,p⟩,low⟩
    obtain ⟨l,h,_⟩ := trip_route p
    exact ⟨⟨l,h⟩,fun _ _ q => low _ _ (route_trip q)⟩
  rintro ⟨⟨_,p⟩,low⟩
  refine ⟨⟨_,route_trip p⟩,?_⟩
  intro d _ q
  obtain ⟨l,r,_⟩ := trip_route q
  exact low d l r

def Rigid (G : Network V) (L : ℕ) (p : ℕ → V) :=
  (∀ i < L, ∃ c, G (p i) (p (i+1)) c) ∧
  ∃ c, Least G (p 0) (p L) c ∧
  ∀ u i j c₁ c₂, Trip G (p 0) u c₁ i → Trip G u (p L) c₂ j → c₁+c₂ = c →
    i+j = L ∧ u = p i

def UniqueArc (G : Network V) (L : ℕ) (p : ℕ → V) :=
  Directed (supportNet G) (p 0) (p L) L ∧
  ∀ u i j, Directed (supportNet G) (p 0) u i → Directed (supportNet G) u (p L) j →
    i+j = L ∧ u = p i

theorem realize {P : ℕ → V} (e : ∀ i < m, ∃ c, G (P i) (P (i+1)) c) :
    ∃ c, Trip G (P 0) (P m) c m := by
  induction m generalizing P with
  | zero => exact ⟨_,.nil _⟩
  | succ m ih =>
    obtain ⟨_,f⟩ := e 0 (by omega)
    obtain ⟨_,r⟩ := ih (P:=fun t => P (t+1)) (fun i hi => e (i+1) (by omega))
    exact ⟨_,.cons f r⟩

theorem unique_arc {p : ℕ → V} (h : Rigid G m p) (zero : ZeroNet G) : UniqueArc G m p := by
  obtain ⟨_,r⟩ := realize h.1
  obtain ⟨c,⟨⟨_,q⟩,_⟩,rigid⟩ := h.2
  have zc {a b : V} {v l} (s : Trip G a b v l) : v = 0 := by
    induction s with
    | nil => rfl
    | cons e _ ih => rw [zero e,ih,zero_add]
  exact ⟨trip_directed r,fun u i j a b => rigid u i j _ _
    (directed_trip zero a) (directed_trip zero b) (by rw [zc q,zero_add])⟩

end BH.Source
