import PartCompare
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
namespace Guard
def scan : Box Packet ((ℕ × ℕ) × ℕ × ℕ × Tape × Tape × Store) where
  S := Packet × Scan
  start t := (t,zero)
  step
    | (c::x,z) => some (x,put c z)
    | ([],_) => none
  out
    | ([],z) => some ((z.s,z.d),z.n,z.a,z.tag,z.x,z.m)
    | _ => none
theorem scanT (l r : Packet) (z : Scan) :
    Within scan.step l.length (l.reverse++r,z) (r,l.foldr put z) := by
  induction l generalizing r with
  | nil => exact .exactT (.refl _)
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (ih (a::r)).trans (.one rfl)
abbrev Bundle := ℕ × ℕ × Tape × Tape × Store
def inspect := scan ▷▷ compare.carry Bundle
def checked (z : Scan) : Bool × Bundle :=
  (decide (0<z.s) && decide (z.d+z.d ≤ z.s),z.n,z.a,z.tag,z.x,z.m)
theorem inspectT (l : Packet) :
    let z := l.foldr put zero
    inspect.Runs (Box.join l.length (z.s+z.d+1+1)) l.reverse (checked z) := by
  intro z
  have h := scanT l [] zero
  rw [List.append_nil] at h
  have v : scan.Runs l.length l.reverse ((z.s,z.d),z.n,z.a,z.tag,z.x,z.m) := ⟨_,h,rfl,rfl⟩
  exact v.seqT ((compareT z.s z.d).keep _)
end Guard
end GraphRegularity.Gate.Trial.Partition.Looped
