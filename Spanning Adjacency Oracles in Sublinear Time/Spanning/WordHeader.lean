import Spanning.WordPass

namespace Spanning.Stage.Word
open Finset Multi Color Memory.CPU
variable {n : ℕ}

theorem extract_mem (I : Input n) (hn : 2 ≤ n) (m : Mode) (old : ℕ → Bool)
    (i : Positions n) :
    i ∈ (extract I m old).val ↔ i ∈ occupied I.graph (base m n) := by
  have h := congrArg Header.used (Start.run_matches I hn m old)
  rw [(setup_ok I hn m).1] at h
  change (univ.filter fun j : Positions n => (Start.run I m old).val.bits j.val = true)
    = occupied I.graph (base m n) at h
  rw [← h,extract,(indices_spec ..).1]
  simp

/-- Attach only membership proofs to the emitted positions. The list
of position values is unchanged. -/
def schedule (I : Input n) (hn : 2 ≤ n) (m : Mode) (old : ℕ → Bool) :
    List (Indices I m) :=
  (extract I m old).val.attach.map fun i =>
    ⟨i.1,(extract_mem I hn m old i.1).mp i.2⟩

theorem schedule_perm (I : Input n) (hn : 2 ≤ n) (m : Mode) (old : ℕ → Bool) :
    (schedule I hn m old).Perm univ.toList := by
  have e : (schedule I hn m old).map Subtype.val = (extract I m old).val := by
    rw [schedule,List.map_map]
    exact List.attach_map_subtype_val _
  have nd : (schedule I hn m old).Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [e,extract,(indices_spec ..).1]
    exact (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
  intro i
  simp only [mem_toList,mem_univ,iff_true]
  have m' := (extract_mem I hn m old i.val).mpr i.property
  rw [← e] at m'
  obtain ⟨j,hj,h⟩ := List.mem_map.mp m'
  exact (show j = i from Subtype.ext h) ▸ hj

def measured (I : Input n) (m : Mode) : Memory.CPU.Task (Header n) :=
  let old := fun _ : ℕ => false
  let t := Start.run I m old
  ⟨Start.readHeader t.val,t.steps+(extract I m old).steps⟩

theorem header_trace (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    (measured I m).val = (setup I hn m).val ∧
    (measured I m).steps ≤ (setup I hn m).steps :=
  ⟨Start.run_matches I hn m _,(combined_fee I m _).trans_eq (setup_ok I hn m).2.symm⟩

end Spanning.Stage.Word
