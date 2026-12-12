import Mathlib.Data.Vector.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! Directed residual search. Each round inserts routes only for
previously undiscovered vertices. Every inserted route points into
the preceding table, preventing repeated tails inside a route. -/
namespace LightEFTSpanners.Flow
open Finset
variable {n : ℕ}

abbrev V (n : ℕ) := Fin n
abbrev Arcs (n : ℕ) := List (V n × V n)
abbrev Residual (n : ℕ) := V n → V n → Bool
abbrev Search (n : ℕ) := Vector (Option (Arcs n)) n

def Known (d : Search n) (u : V n) : Prop := d[u.val].isSome = true
def marked (d : Search n) := univ.filter fun u : V n => d[u.val].isSome
def Closed (g : Residual n) (d : Search n) : Prop :=
  ∀ u v, g u v = true → Known d v → Known d u

inductive Route (g : Residual n) (t : V n) : V n → Arcs n → Prop
  | stop : Route g t t []
  | go {u v : V n} {xs : Arcs n} (edge : g u v = true)
      (tail : Route g t v xs) : Route g t u ((u,v)::xs)

def Consistent (g : Residual n) (t : V n) (d : Search n) : Prop :=
  Known d t ∧ ∀ u : V n, ∀ xs, d[u.val] = some xs →
    Route g t u xs ∧ (xs.map Prod.fst).Nodup ∧ ∀ v ∈ xs.map Prod.fst, Known d v

def first (g : Residual n) (d : Search n) (u : V n) :=
  (List.finRange n).find? fun v => g u v && d[v.val].isSome

def round (g : Residual n) (d : Search n) : Search n :=
  Vector.ofFn fun u =>
    match d[u.val] with
    | some l => some l
    | none => (first g d u).bind fun v => (d[v.val]).map fun l => (u,v)::l

def search (g : Residual n) (t : V n) : ℕ → Search n :=
  Nat.rec (Vector.ofFn fun u => if u=t then some [] else none)
    (fun _ d => round g d)

variable (g : Residual n) (d : Search n) (t : V n)

theorem round_eq (u : V n) : (round g d)[u.val] =
    match d[u.val] with
    | some l => some l
    | none => (first g d u).bind fun v => (d[v.val]).map fun l => (u,v)::l := by
  simp only [round,Vector.getElem_ofFn,Fin.eta]

theorem known_mono (u : V n) (hu : Known d u) : Known (round g d) u := by
  unfold Known at *
  rw [round_eq]
  cases hd : d[u.val] <;> simp_all

theorem step_known (u v : V n) (he : g u v = true) (hv : Known d v) :
    Known (round g d) u := by
  have h : (first g d u).isSome := List.find?_isSome.mpr
    ⟨v,by simp,by rw [Bool.and_eq_true]; exact ⟨he,hv⟩⟩
  unfold Known
  rw [round_eq]
  cases d[u.val] with
  | some l => rfl
  | none =>
    cases hh : first g d u with
    | none => simp [hh] at h
    | some w =>
      have hw := List.find?_some hh
      rw [Bool.and_eq_true] at hw
      simpa using hw.2

theorem round_consistent (h : Consistent g t d) : Consistent g t (round g d) := by
  refine ⟨known_mono g d t h.1,?_⟩
  intro u xs hx
  rw [round_eq] at hx
  cases hu : d[u.val] with
  | some l =>
    rw [hu] at hx
    obtain ⟨hr,hd,hk⟩ := h.2 u xs (hu.trans hx)
    exact ⟨hr,hd,fun v hv => known_mono g d v (hk v hv)⟩
  | none =>
    rw [hu] at hx
    obtain ⟨v,hv,hy⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨ys,hs,rfl⟩ := Option.map_eq_some_iff.mp hy
    have hw := List.find?_some hv
    rw [Bool.and_eq_true] at hw
    obtain ⟨he,hv'⟩ := hw
    obtain ⟨hr,hd,hk⟩ := h.2 v ys hs
    refine ⟨.go he hr,List.nodup_cons.mpr ⟨?_,hd⟩,?_⟩
    · intro hm
      have hf := hk u hm
      simp [Known,hu] at hf
    · intro w hw
      rcases List.mem_cons.mp hw with hw | hm
      · exact hw.symm ▸ step_known g d u v he hv'
      · exact known_mono g d w (hk w hm)

theorem search_consistent (k : ℕ) : Consistent g t (search g t k) := by
  induction k with
  | zero =>
    change Consistent g t (Vector.ofFn (fun u => if u=t then some [] else none))
    constructor
    · simp [Known]
    · intro u xs hx
      simp only [Vector.getElem_ofFn,Fin.eta] at hx
      split at hx
      · rename_i he
        cases hx
        subst u
        exact ⟨.stop,by simp,by simp⟩
      · contradiction
  | succ k ih => exact round_consistent g _ t ih

end LightEFTSpanners.Flow
