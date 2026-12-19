import OnlineReachabilityPreservers.WindowStripCut
import OnlineReachabilityPreservers.WindowStripTerminal

/-! Coordinates on the permutation labels. Each shift preserves the
empty coordinate of every state. Pick a state on which the output has
nonzero empty coordinate, consistently across the orbit. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
abbrev Tag (n d : ℕ) := Label n 64 d
variable {n d : ℕ} [Nontrivial (ZMod d)] {i j : Fin n}

def bottom (n : ℕ) : Test n 64 := ⟨[],by simp⟩

def live (g : Tag n d) := {v | g v (bottom n) ≠ 0}

theorem inhabited_live (g : Tag n d) : (live g).Nonempty := by
  refine ⟨g.symm seed,?_⟩
  simp [live,bottom,seed]

def sample (g : Tag n d) := (inhabited_live g).choose

theorem sample_live (g : Tag n d) : g (sample g) (bottom n) ≠ 0 :=
  (inhabited_live g).choose_spec

theorem sample_move (i : Fin n) (a : ZMod d) (g : Tag n d) :
    sample (shift 64 i a * g) = sample g := by
  have eq : live (shift 64 i a * g) = live g := by
    ext
    simp [live,shift_apply,move,gate,bottom]
  unfold sample
  congr 1

def axis (i : Fin n) (g : Tag n d) : ZMod d :=
  g (sample g) ⟨[i],by simp⟩

theorem axis_move (i j : Fin n) (a : ZMod d) (g : Tag n d) :
    axis i (shift 64 j a * g) = axis i g + if i = j then a else 0 := by
  unfold axis
  rw [sample_move,Equiv.Perm.mul_apply,shift_apply]
  have eq : rest (n := n) (limit := 64) ⟨[i],by simp⟩ = bottom n := rfl
  simp [move,gate,eq,sample_live]

def clear (i : Fin n) (g : Tag n d) := shift 64 i (-axis i g) * g

@[simp] theorem axis_clear (i : Fin n) (g : Tag n d) : axis i (clear i g) = 0 := by
  simp [clear,axis_move]

theorem axis_other (ne : i ≠ j) (g : Tag n d) : axis i (clear j g) = axis i g := by
  simp [clear,axis_move,ne]

@[simp] theorem clear_move (i : Fin n) (a : ZMod d) (g : Tag n d) :
    clear i (shift 64 i a * g) = clear i g := by
  simp [clear,axis_move,← mul_assoc,← shift_add,add_comm]

theorem clear_other (near : ¬ Apart i j) (ne : i ≠ j) (a : ZMod d) (g : Tag n d) :
    clear i (shift 64 j a * g) = shift 64 j a * clear i g := by
  simp only [clear,axis_move,ite_eq_right ne,add_zero,← mul_assoc,commute near (-axis i g) a]

@[simp] theorem restore (i : Fin n) (g : Tag n d) :
    shift 64 i (axis i g) * clear i g = g := by
  simp [clear,← mul_assoc,← shift_add]

@[simp] theorem clear_fixed {g : Tag n d} (e : axis i g = 0) : clear i g = g := by
  simp [clear,e]

end OnlineReachabilityPreservers.WindowStrip
