import Obstacle.Gap
namespace VeryFaulty.Unit.AB
open Tracks Corridor Sum Finset
variable {S P A C : Type} {h : ℕ} (T : System S P A h) (o : C)
variable [Fintype S] [Fintype A] [Fintype P] [Fintype C]

def marked (r : RouteId S A C) : N S P A C h × N S P A C h → Prop
  | (inl x,inl y) => Own T r x y
  | _ => False

noncomputable def owned (r : RouteId S A C) := by
  classical
  exact (core T o (fun _ => true)).filter (marked T r)

theorem disjoint {r w : RouteId S A C} (ne : r ≠ w) :
    Disjoint (owned T o r) (owned T o w) := by
  classical
  apply disjoint_left.mpr
  rintro ⟨x|x,y|y⟩ a b <;> simp only [owned,mem_filter,marked] at a b
  · exact ne (unique T a.2 b.2)
  all_goals exact a.2

theorem remove_eq {V R : Type} (K : (R → Bool) → Edges V)
    (M : R → V × V → Prop)
    (eq : ∀ z p, p ∈ K z ↔ p ∈ K (fun _ => true) ∧ ∀ r, M r p → z r = true) :
    K = pruning (K (fun _ => true)) (fun r => by
      classical
      exact (K (fun _ => true)).filter (M r)) := by
  classical
  funext z
  apply Finset.ext
  intro p
  rw [eq z p]
  simp only [pruning,mem_filter]
  exact ⟨fun ⟨a,b⟩ => ⟨a,fun i h => b i h.2⟩,fun ⟨a,b⟩ => ⟨a,fun i h => b i ⟨a,h⟩⟩⟩

theorem exact_pruning :
    core T o = pruning (core T o (fun _ => true)) (owned T o) := by
  apply remove_eq (core T o) (marked T)
  rintro z ⟨x|⟨d,i⟩,y|⟨e,j⟩⟩ <;>
    simp only [core,Corridor.mem,Arc,network,marked] <;> simp [and_assoc]

theorem repaired [DecidableEq C] [DecidableEq A] (hh : 0 < h) :
    Code (pruning (core T o (fun _ => true)) (owned T o))
      (left T o) right x (y T) (dist h) h := by
  rw [← exact_pruning]
  exact code T o hh

theorem distinct [DecidableEq C] [DecidableEq A] (hh : 0 < h) (c : C) :
    Function.Injective (fun r : RouteId S A C => (x r,y T r)) := by
  classical
  intro r w eq
  by_contra ne
  let z := fun i => decide (i = r)
  have p := (repaired T c hh).yes z r (by simp [z])
  rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2] at p
  have := (repaired T c hh).no z w (by simp [z,Ne.symm ne]) _ p
  omega
end VeryFaulty.Unit.AB
