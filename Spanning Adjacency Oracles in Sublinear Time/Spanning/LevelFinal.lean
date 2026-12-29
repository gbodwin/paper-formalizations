import Spanning.LevelPages
import Spanning.LevelReps

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

abbrev Requests (n : ℕ) := Slot n → Scratch n
abbrev Triple (n : ℕ) := Vertex n × Vertex n × Vertex n

def putRow (h : Trace n) (u : Requests n) (z : Slot n) : List (Triple n) :=
  if h.limit z.2 = z.1 then
    (reps (h.rows z.1) (u z) z.2 (p.sample z.1 z.2)).val.map (fun e => (z.2,e))
  else []

theorem put_length (h : Trace n) (u : Requests n) (z : Slot n) :
    (putRow p h u z).length ≤ (p.sample z.1 z.2).length := by
  rw [putRow]
  split
  · rw [List.length_map]
    exact (reps_cost ..).1
  · exact Nat.zero_le _

noncomputable def finals (h : Trace n) (u : Requests n) :=
  (page p).toList.flatMap (putRow p h u)

theorem final_iff (u : Requests n) (v c w : Vertex n) :
    (v,c,w) ∈ finals p (trace p p.rounds).val u ↔ witness p v c = some w := by
  rw [finals,List.mem_flatMap]
  constructor
  · rintro ⟨⟨t,y⟩,ht,q⟩
    rw [putRow] at q
    dsimp only at q
    rw [trace_limit p _ _ (stop_lt p y)] at q
    split at q
    · rename_i eq
      subst t
      obtain ⟨e,m,equal⟩ := List.mem_map.mp q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      rw [trace_rows p _ _ (stop_lt p y).le] at m
      exact (final_reps p _ _ _ _).mp m
    · contradiction
  · intro q
    refine ⟨(stop p v,v),mem_toList.mpr ((page_ok ..).mpr (stop_lt p v)),?_⟩
    rw [putRow]
    dsimp only
    rw [trace_limit p _ _ (stop_lt p v),ite_eq_left rfl,trace_rows p _ _ (stop_lt p v).le]
    exact List.mem_map.mpr ⟨(c,w),(final_reps p _ v c w).mpr q,rfl⟩

end Spanning.Levels
