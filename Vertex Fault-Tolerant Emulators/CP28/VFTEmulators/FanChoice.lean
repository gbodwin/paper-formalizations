import VFTEmulators.FanEnd
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def pref (b : ℕ) : Finset (N m p) := if b = 5 then {z} else
  if b = 7 then {w,r,t} else if b = 8 then {w,z} else ∅
def predicate (e : Sym2 (N m p)) :=
  forces (input J p) (H J R e) (costW J) 3 5 (orientation e).1 (orientation e).2
def chooseFaults {D : Type} (P : Finset D → Prop) (F : Finset D) :=
  if P F then F else if h : ∃ E, P E then h.choose else ∅
def chosen (e : Sym2 (N m p)) := chooseFaults (predicate J R e) (pref (block J e))
theorem sound (e : Sym2 (N m p)) (h : e ∈ span J R) : predicate J R e (chosen J R e) := by
  have yes : ∃ E, predicate J R e E := ((rule J R e).mp h).2
  unfold chosen chooseFaults
  split_ifs with a
  · exact a
  exact yes.choose_spec
theorem preferred {i j : N m p} {F : Finset (N m p)} (g : Force J R i j F)
    (h : pref (tag J i j) = F) : chosen J R s(i,j) = F := by
  have pos : predicate J R s(i,j) F := by
    unfold predicate
    rcases Sym2.eq_iff.mp (orient_eq s(i,j)) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact g
    have t := rev J R g
    unfold Force at t
    rw [Sym2.eq_swap (a := j)] at t
    exact t
  change chooseFaults _ (pref (tag J i j)) = _
  rw [h,chooseFaults,ite_eq_left pos]
theorem flat (e : Sym2 (N m p)) : projectEdge id e = e := orient_eq e
def view : Inter.View (N m p) (span J R) 3 where
  G := span J R
  π := id
  rank := rank J
  F := chosen J R
  inj := (unique J).injOn
  inc := by intro e a;rw [flat];exact a
  unique := by intro e _ g _ eq;simpa only [flat] using eq
theorem fresh (ok : Good J R) (τ : ℕ) (i j : Fin m) (hi : untouched R (x i))
    (hj : untouched R (y j)) :
    (x i,y j) ∈ Chrono.psi (view J R) τ 2 (last m p) := by
  have L := Xarm J R i hi
  have M := finish J R ok
  have B := rev J R (Yarm J R j hj)
  refine entered (view J R) τ (x := x i) (y := y j) (u := u) (v := v)
    ⟨by simp,(accept J R _ _).mpr ⟨by simp [tag],_,L⟩⟩
    ⟨by simp,(accept J R _ _).mpr ⟨by simp [tag],_,M⟩⟩
    ⟨by simp,(accept J R _ _).mpr ⟨by simp [tag],_,B⟩⟩
    (sooner J (by change 7 < 8;decide)) (sooner J (by change 5 < 8;decide))
    (by simp [view]) ?_
  intro e h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;>
    simp [view,preferred J R L rfl,preferred J R M rfl,preferred J R B rfl]

end
end VFTEmulators.Gadget
