import UniqueShortestPaths.Traversal
import Mathlib.Algebra.Group.Fin.Basic

/-! Read an ordinary path by cutting a recovered face cycle at
the specified closing edge, in either direction. The closing edge
has an occurrence even on a one-vertex path. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing Polar
open scoped Classical
variable {V E J X : Type*} [TopologicalSpace X]
  {s : Skeleton V E X} {F : J → C(Disk,X)} {i : J}

theorem advance_one {n : ℕ} [NeZero n] (j : Fin n) : advance j = j + 1 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    apply Fin.ext
    rw [Fin.val_add_one]
    unfold advance
    split
    · rw [ite_eq_right (by intro h;subst j;simp_all)]
    rw [ite_eq_left (by apply Fin.ext; simp;omega)]
    rfl

theorem advance_cast {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (j : Fin n) :
    advance (finCongr h j) = finCongr h (advance j) := by subst m;rfl

theorem advance_ord {n : ℕ} (j : Fin n) : advance j.castSucc = j.succ := by
  unfold advance
  rw [dite_eq_left (by simp)]
  rfl

@[simp] theorem advance_last (n : ℕ) : advance (Fin.last n) = 0 := by
  rw [advance_one,Fin.last_add_one]

namespace Round
variable (r : Round s F i)

def step (d : OnFace s F i) : OnFace s F i := r.k (@advance r.n r.nz (r.k.symm d))

theorem joined (d : OnFace s F i) :
    s.pole d.val (!(r.sign d)) = s.pole (r.step d).val (r.sign (r.step d)) := by
  simpa only [r.k.apply_symm_apply,step] using r.next (r.k.symm d)

def direction (rev : Bool) (d : OnFace s F i) := xor rev (r.sign d)

def start (rev : Bool) (d : OnFace s F i) := s.pole d.val (r.direction rev d)
def finish (rev : Bool) (d : OnFace s F i) := s.pole d.val (!(r.direction rev d))

def Forward (rev : Bool) (a b : OnFace s F i) :=
  if rev then r.step b = a else r.step a = b

theorem consecutive (rev : Bool) (a b : OnFace s F i) (h : r.Forward rev a b) :
    r.finish rev a = r.start rev b := by
  cases rev
  · have he : r.step a = b := h
    subst b
    simpa [finish,start,direction] using r.joined a
  have he : r.step b = a := h
  subst a
  simpa [finish,start,direction] using (r.joined b).symm

theorem arrange (rev : Bool) (d : OnFace s F i) {m : ℕ} (h : m + 1 = r.n) :
    ∃ order : Fin (m+1) ≃ OnFace s F i, order (Fin.last _) = d ∧
      ∀ j, r.Forward rev (order j) (order (advance j)) := by
  let _ := r.nz
  let e := (finCongr h).trans r.k
  have st (j : Fin (m+1)) : r.step (e j) = e (advance j) := by
    simp only [step,e,Equiv.trans_apply,Equiv.symm_apply_apply,advance_cast]
  let t := e.symm d
  cases rev
  · let shift : Equiv.Perm (Fin (m+1)) :=
      ⟨fun j => t + j - Fin.last m,fun j => j + Fin.last m - t,
        by intro j; change t+j-Fin.last m+Fin.last m-t=j; abel,
        by intro j; change t+(j+Fin.last m-t)-Fin.last m=j; abel⟩
    refine ⟨shift.trans e,?_,?_⟩
    · change e (e.symm d + _ - _) = _
      rw [add_sub_cancel_right,e.apply_symm_apply]
    intro j
    change r.step (e (t+j-Fin.last m)) = e (t+advance j-Fin.last m)
    rw [st,advance_one,advance_one];congr 1;abel
  let shift : Equiv.Perm (Fin (m+1)) :=
    ⟨fun j => t + Fin.last m - j,fun j => t + Fin.last m - j,
      by intro j; exact sub_sub_cancel (t+Fin.last m) j,
      by intro j; exact sub_sub_cancel (t+Fin.last m) j⟩
  refine ⟨shift.trans e,?_,?_⟩
  · change e (e.symm d + _ - _) = _
    rw [add_sub_cancel_right,e.apply_symm_apply]
  intro j
  change r.step (e (t+Fin.last m-advance j)) = e (t+Fin.last m-j)
  rw [st,advance_one,advance_one];congr 1;abel

/-- Ordinary face reading. Slots are exactly all edge occurrences,
starting just after the endpoint edge in the indicated direction.
Only the initial vertex of each slot is specified. -/
structure Word (rev : Bool) (closing : E) (p : Path V) where
  order : Fin (p.sides.length+1) ≃ OnFace s F i
  anchor : (order (Fin.last _)).val = closing
  follows : ∀ j, r.Forward rev (order j) (order (advance j))
  label : ∀ j, p.corner j = r.start rev (order j)

theorem exists_word (rev : Bool) (d : OnFace s F i) :
    ∃ p : Path V, Nonempty (r.Word rev d.val p) := by
  let m := r.n - 1
  have he : m + 1 = r.n := Nat.sub_add_cancel (Nat.pos_of_ne_zero r.nz.out)
  obtain ⟨order,ho,hs⟩ := r.arrange rev d he
  let f := fun j => r.start rev (order j)
  let p := Path.tabulate f
  have eq : p.sides.length + 1 = m+1 := congrArg Nat.succ (Path.slots f)
  refine ⟨p,⟨⟨(finCongr eq).trans order,?_,?_,?_⟩⟩⟩
  · rw [Equiv.trans_apply,show finCongr eq (Fin.last _) = Fin.last _ from
      Fin.ext (Path.slots f),ho]
  · intro j
    simp only [Equiv.trans_apply,← advance_cast]
    exact hs _
  intro j
  exact Path.at_slot f j

variable {r} {rev : Bool} {closing : E} {p : Path V}
theorem Word.follow (h : r.Word rev closing p) (j : Fin (p.sides.length+1)) :
    p.corner (advance j) = r.finish rev (h.order j) :=
  (h.label _).trans (r.consecutive rev _ _ (h.follows j)).symm

theorem Word.edge (h : r.Word rev closing p) (j : Fin p.sides.length) :
    p.sides.get j = (r.start rev (h.order j.castSucc),r.finish rev (h.order j.castSucc)) := by
  rw [← Path.endpoints,h.label,← advance_ord,h.follow]

theorem Word.last (h : r.Word rev closing p) :
    (p.target,p.source) =
      (r.start rev (h.order (Fin.last _)),r.finish rev (h.order (Fin.last _))) := by
  rw [← h.label,← h.follow,advance_last,Path.corner_zero,Path.corner_last]

end Round
end UniqueShortestPaths.Surface
end
