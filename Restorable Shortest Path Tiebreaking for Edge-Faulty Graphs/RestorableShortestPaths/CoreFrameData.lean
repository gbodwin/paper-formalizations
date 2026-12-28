import RestorableShortestPaths.CoreFrameShrink

/-!
# Preparing the actual incoming table data

A sender broadcasts one stream to its neighbors, keeping its own copy.
Base blocks are tagged by source. Intermediate blocks are tagged by
(source, edge). Each receiver uses just these two flat streams per port.
A missing intermediate record is supplied from the earlier base stream
only when the failure was outside the narrow test window.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

open Binary

variable {n bits H L B σ q cap c : Nat} {G : Graph (Fin n)} {A : State n}
    {a : Shift (addresses₁ n) q} {U : Memory n (addresses₁ n)}
    {s x : Fin n} {e : Arc (Fin n)}

abbrev Mail (n : Nat) := Fin n → Block

def sendBase (A : State n) (bits σ H : Nat) : Mail n :=
  fun x => stream bits H σ id (baseTable A H x)

def source (n : Nat) (i : Fin (addresses₁ n)) : Fin n := ((id₁ n).symm i).1

def sendLower (A : State n) (U : Memory n (addresses₁ n)) (bits σ H B : Nat) : Mail n :=
  fun x => stream bits H (capacity₁ σ H B) (source n) (records A U H B x)

def baseFrom (bits σ H : Nat) (raw : Mail n) (s : Fin n) : Data n :=
  fun x _ => recover n n bits H σ (raw x) s

def lowerFrom (bits σ H B : Nat) (raw lower : Mail n) (s : Fin n) : Data n :=
  fun x K => match K with
    | [e] =>
      let old := (baseFrom bits σ (stored H B) raw s x []).map (shrink H)
      if (old.bind (fun r => r.find H e)).isSome then
        recover n (addresses₁ n) bits H (capacity₁ σ H B) (lower x) (id₁ n (s,e))
      else old
    | _ => none

theorem baseFrom_eq (h : Preparation G A a bits σ (stored L B)) (s : Fin n) :
    baseFrom bits σ (stored L B) (sendBase A bits σ (stored L B)) s =
      data₀ (row A s) L B := by
  funext x K
  rw [baseFrom,sendBase]
  exact congrFun (stream_exact (h.table x) id) s

theorem lowerFrom_eq (h : Preparation G A a bits σ (stored H B))
    (ht : ∀ x, Frameable bits H (capacity₁ σ H B) (records A U H B x)) (s : Fin n) :
    lowerFrom bits σ H B (sendBase A bits σ (stored H B)) (sendLower A U bits σ H B) s =
      intermediate A U s H B := by
  funext x K
  have he : (baseFrom bits σ (stored H B) (sendBase A bits σ (stored H B)) s x []).map
      (shrink H) = gather (row A s) H x := by
    rw [baseFrom_eq h]
    exact base_shrink A x s (show H ≤ stored H B by unfold stored width;omega)
  cases K with
  | nil => rfl
  | cons e K =>
    cases K with
    | cons => rfl
    | nil =>
      simp only [lowerFrom,he,sendLower,stream_exact (ht x)]
      change (if tested (row A s) H e x then records A U H B x (id₁ n (s,e))
        else gather (row A s) H x) = _
      by_cases hh : tested (row A s) H e x = true
      · rw [ite_eq_left hh,records,sparse]
        simp only [Equiv.symm_apply_apply,tested_active hh,ite_true]
      · rw [ite_eq_right hh,intermediate,ite_eq_right hh]

def Bounded (n c length : Nat) (raw : Mail n) : Prop :=
  ∀ x, (raw x).length = length ∧ ∀ b, some b ∈ raw x → b.length ≤ allowance n c

theorem baseBounded (h : WireLimit n c bits q) (hn : 2 ≤ n) (A : State n) (σ H : Nat) :
    Bounded n c (σ*(H+2)) (sendBase A bits σ H) := by
  intro x
  exact ⟨stream_cost _ _ _ _ _,fun _ hb => stream_width h (ids_bound hn) id hb⟩

theorem lowerBounded (h : WireLimit n c bits q) (hn : 2 ≤ n) (A : State n)
    (U : Memory n (addresses₁ n)) (σ H B : Nat) :
    Bounded n c (capacity₁ σ H B*(H+2)) (sendLower A U bits σ H B) := by
  intro x
  exact ⟨stream_cost _ _ _ _ _,fun _ hb => stream_width h (ids₁_bound hn) (source n) hb⟩

end RestorableShortestPaths.Distributed.Truncated.Blocks
