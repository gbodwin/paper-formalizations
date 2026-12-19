import OnlineReachabilityPreservers.WindowStripFiber
import OnlineReachabilityPreservers.WindowStripCode

/-! The vertices alternate between spine positions and intermediate
vertices. Every boundary between successive positions carries one
family of supporting paths. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
namespace Layout

abbrev Dim (N : ℕ) := 3*N+1
abbrev Place (N : ℕ) := Fin (2*N+1)
abbrev Edge (N : ℕ) := Fin (2*N)
variable {N : ℕ}

def node (k : Place N) : Band (Dim N) where
  lo := ⟨3*k.val/2,by unfold Dim;omega⟩
  hi := ⟨(3*k.val+1)/2,by unfold Dim;omega⟩
  close := by simp only [Apart];omega

def arm (j : Edge N) : Band (Dim N) where
  lo := ⟨(3*j.val+1)/2,by unfold Dim;omega⟩
  hi := ⟨(3*j.val+1)/2+1,by unfold Dim;omega⟩
  close := by simp only [Apart];omega

def spine (i : Fin (N+1)) : Place N := ⟨2*i.val,by omega⟩

theorem spine_injective : Function.Injective (spine (N := N)) := by
  intro i j e
  exact Fin.ext (by have := congrArg Fin.val e;simp only [spine] at this;omega)

def side (j : Edge N) (s : Bool) : Place N := if s then j.succ else j.castSucc

def pos (j : Edge N) (k : Place N) : ℕ :=
  if k.val ≤ j.val then (node k).hi.val else (node k).lo.val + 1

theorem atPos (j : Edge N) (k : Place N) : (node k).AtLevel (pos j k) := by
  simp only [pos,Band.AtLevel,Touch,node]
  split <;> omega

theorem atArm (j : Edge N) : (arm j).AtLevel (arm j).hi.val := by
  simp only [Band.AtLevel,Touch,arm]
  omega

theorem arm_ne (j : Edge N) : (arm j).lo ≠ (arm j).hi := by
  intro eq
  have := congrArg Fin.val eq
  simp only [arm] at this
  omega

theorem pos_le {j : Edge N} {k : Place N} (low : k.val ≤ j.val) :
    pos j k ≤ (arm j).lo.val := by
  simp only [pos,ite_eq_left low,node,arm]
  omega

theorem pos_gt {j : Edge N} {k : Place N} (high : j.val < k.val) :
    (arm j).hi.val < pos j k := by
  simp only [pos,ite_eq_right high.not_ge,node,arm]
  omega

theorem arm_left {i j : Edge N} (h : i.val < j.val) : (arm i).hi.val ≤ (arm j).lo.val := by
  simp only [arm]
  omega

theorem arm_right {i j : Edge N} (h : j.val < i.val) : (arm j).hi.val < (arm i).hi.val := by
  simp only [arm]
  omega

theorem common_left (j : Edge N) : (node (side j false)).hi = (arm j).lo := rfl

theorem common_right (j : Edge N) : (node (side j true)).lo = (arm j).hi := by
  apply Fin.ext
  simp [side,arm,node]
  omega

theorem left_free (j : Edge N) :
    (arm j).hi ≠ (node (side j false)).lo ∧ (arm j).hi ≠ (node (side j false)).hi := by
  simp [side,arm,node,Fin.ext_iff]
  omega

theorem right_free (j : Edge N) :
    (arm j).lo ≠ (node (side j true)).lo ∧ (arm j).lo ≠ (node (side j true)).hi := by
  simp [side,arm,node,Fin.ext_iff]
  omega

def other (j : Edge N) : Edge N :=
  ⟨if j.val%2 = 0 then j.val+1 else j.val-1,by split <;> omega⟩

def parity (j : Edge N) := decide (j.val%2 = 1)

theorem opposite (j : Edge N) : parity j ≠ parity (other j) := by
  simp only [parity,other]
  split <;> simp <;> omega

theorem paired (j : Edge N) : (arm j).Separate (arm (other j)) := by
  simp only [Band.Separate,ne_eq,Fin.ext_iff,arm,other]
  split <;> omega

theorem span {i j : Fin (N+1)} {k : Edge N}
    (a : (spine i).val ≤ k.val) (b : k.val < (spine j).val) :
    (spine i).val ≤ (other k).val ∧ (other k).val < (spine j).val := by
  simp only [spine,other] at *
  split <;> omega

end Layout
end OnlineReachabilityPreservers.WindowStrip
