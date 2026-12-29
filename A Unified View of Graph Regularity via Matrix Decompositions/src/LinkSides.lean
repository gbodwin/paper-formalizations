import LinkMask
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Exhaust
variable {V : Type} [DecidableEq V]
def strings : ℕ → List Tape
  | 0 => [[]]
  | i+1 => (strings i).map (fun t => true::t) ++ (strings i).map (fun t => false::t)
def word (x s : List V) := (Gate.mask x s.toFinset).reverse
theorem omitLast (x s : List V) (a : V) (h : a ∉ x) (hs : s ∈ x.sublists) :
    word (x++[a]) s = false :: word x s := by
  have z : a ∉ s := fun u => h ((List.mem_sublists.mp hs).subset u)
  simp [word,Gate.mask,Gate.mark,z]
theorem addLast (x s : List V) (a : V) (h : a ∉ x) :
    word (x++[a]) (s++[a]) = true :: word x s := by
  have e : Gate.mask x (s++[a]).toFinset = Gate.mask x s.toFinset := by
    apply List.map_congr_left
    intro b hb
    have t : b ≠ a := by rintro rfl;exact h hb
    simp [Gate.mark,t]
  rw [word,Gate.mask,List.map_append,←Gate.mask,e]
  simp [Gate.mark,word]
theorem words (x : List V) (hx : x.Nodup) :
    (x.sublists.map (word x)).reverse = strings x.length := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    have h : a ∉ x := fun u => (List.nodup_append.mp hx).2.2 a u a (by simp) rfl
    rw [List.sublists_concat,List.map_append,List.reverse_append,List.length_append,
      List.length_singleton,strings,←ih hx.of_append_left,List.map_map]
    congr 1
    · rw [←List.map_reverse,←List.map_reverse,List.map_map]
      exact List.map_congr_left fun s _ => addLast x s a h
    · rw [←List.map_reverse,←List.map_reverse,List.map_map]
      apply List.map_congr_left
      intro s hs
      exact omitLast x s a h (List.mem_reverse.mp hs)
end Exhaust
end GraphRegularity.Gate.Trial.Handoff
