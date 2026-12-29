import BitDecode
import BitFields
import RNext
namespace GraphRegularity.Occ.Stack
open Tr GraphRegularity.RefineRun
variable {n : ℕ}

def cuts (c : Occ.Config (Fin n) n) (P : Part (Fin n)) : List (Attr (Fin n)) :=
  if c.strong then
    strongFields (RefineRun.strong c.e (Equiv.refl _) c.q c.U c.A c.α P.f).1.1
  else weakFields (RefineRun.weak c.e c.q c.U c.A c.α P.f).1.1

def fields (c : Occ.Config (Fin n) n) (P : Part (Fin n)) := prior P ++ cuts c P

theorem tagEq (c : Occ.Config (Fin n) n) (P : Part (Fin n)) (p : Fin n × Fin n) :
    (sample c P).1.1 p = true ↔ signature (fields c P) p.1 = signature (fields c P) p.2 := by
  unfold sample fields cuts
  split
  · simp only [strongNext,tab_eq]; exact strongTags _ _ _
  · simp only [weakNext,tab_eq]; exact weakTags _ _ _

theorem initLength (P : Part (Fin n)) : (encodePart P).length = P.k*(n+1) := by
  rw [priorCode,packedLen,priorLength,List.length_finRange]

variable [NeZero n]

theorem fieldCap (c : Occ.Config (Fin n) n) (P : Part (Fin n)) :
    (fields c P).length ≤ maxTags n := by
  have k : P.k ≤ n := by simpa using P.size
  rw [fields,List.length_append,priorLength,maxTags]
  apply Nat.add_le_add k
  unfold cuts
  split
  · rw [strongLength]; gcongr
  · change 2 ≤ 2*n*n
    have h : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h

def extra (c : Occ.Config (Fin n) n) (P : Part (Fin n)) :=
  packed (cuts c P) (List.finRange n)

theorem tickMachine (c : Occ.Config (Fin n) n) (he : c.e = Equiv.refl _) (P : Part (Fin n)) :
    ∃ g ref, cycle^[budget n] (.load (encodePart P) (extra c P) []) =
      finished n g ref (encodePart (tick c P).next) := by
  have h : fields c P ≠ [] := by
    have a : 0 < P.k := Nat.zero_lt_of_lt (P.f 0).isLt
    intro e
    have l := congrArg List.length e
    rw [fields,List.length_append,priorLength,List.length_nil] at l
    omega
  have u : encodePart P ++ extra c P = packed (fields c P) (List.finRange n) := by
    rw [priorCode]
    simp [fields,extra,packed,tape]
  have k : P.k ≤ n := by simpa using P.size
  have t := run _ _ _ h u (by rw [initLength]; gcongr) (fieldCap c P) _ (tagEq c P)
  -- The enumeration in the source can be arbitrary. Here it is the identity.
  cases c
  simp only at he
  subst_vars
  exact t

end GraphRegularity.Occ.Stack
