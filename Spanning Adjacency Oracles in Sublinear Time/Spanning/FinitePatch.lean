import Spanning.FiniteArrays

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds CPU
variable {n L R : ℕ} {a : Index (Vertex n)} {B : Banks n L}

theorem put_row (h : Limits n L R) (r : Register.Represents a B)
    (i c w j : W L) (v : Vertex n) (row : i.val < L) (col : j.val < n) :
    Register.Represents (applyPatch a ⟨i.val,c.val,w.val,j.val,v⟩) (putRow B i c w j v) := by
  have ei : enc L i.val = i := Fin.ext (exact_enc i.isLt)
  have ej : enc L j.val = j := Fin.ext (exact_enc j.isLt)
  intro q hq
  obtain ⟨cc,mm,ss,pp⟩ := r q hq
  have atKey (u : ℕ) (hu : u < n) :
      offset n (enc L q) (enc L u) = offset n i j ↔ q = i.val ∧ u = j.val := by
    have z := offset_index h hq row hu col
    rwa [ei,ej] at z
  have atVertex (x : Vertex n) :
      offset n (enc L q) (enc L x.val) = offset n i (enc L v.val) ↔ q = i.val ∧ x = v := by
    have z := offset_index h hq row x.isLt v.isLt
    rwa [ei,← Fin.ext_iff] at z
  by_cases e : q = i.val
  · subst q
    simp only [putRow,applyPatch,Function.update_self,ei,true_and]
    constructor
    · intro u hu
      by_cases eq : u = j.val
      · subst u
        simp [ej]
      · have neq := mt (atKey u hu).mp (fun h => eq h.2)
        rw [ei] at neq
        rw [Function.update_of_ne neq,Function.update_of_ne eq]
        simpa only [ei] using ss u hu
    · intro x
      by_cases eq : x = v
      · subst x; simp
      · have neq := mt (atVertex x).mp (fun h => eq h.2)
        rw [ei] at neq
        rw [Function.update_of_ne neq,Function.update_of_ne eq]
        simpa only [ei] using pp x
  · have ne : enc L q ≠ i := by
      have t := mt (row_index h hq row).mp e
      rwa [ei] at t
    simp only [putRow,applyPatch,Function.update_of_ne e,Function.update_of_ne ne,cc,mm,true_and]
    constructor
    · intro u hu
      have neq := mt (atKey u hu).mp (fun h => e h.1)
      rw [Function.update_of_ne neq]
      exact ss u hu
    · intro x
      have neq := mt (atVertex x).mp (fun h => e h.1)
      rw [Function.update_of_ne neq]
      exact pp x

end Spanning.Memory.Register
