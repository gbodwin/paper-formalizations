import Sheet
namespace Steal.Single
open Code
variable {n : Nat}
abbrev Script (n : Nat) := Block (Cell n)
def back : Script n := .loop (fun a => !a.home) (.act id (some false))
def seek (p : Cell n → Bool) : Script n := .loop p (.act id (some true))
def atPos (b : Base) (z : Int → Cell n) (k : Nat) : Head (Cell n) := ⟨z,b.at0+k⟩
theorem rewind (b : Base) (z : Int → Cell n) (h : ∀ i, (atPos b z i).get.home = decide (i=0))
    (k : Nat) : Exec back (atPos b z k) (atPos b z 0) (2*k+1) := by
  unfold back
  induction k with
  | zero => exact .done (by simp [h])
  | succ k ih =>
    have step : Exec (.act id (some false)) (atPos b z (k+1)) (atPos b z k) 1 := by
      have eq : (atPos b z (k+1)).edit (atPos b z (k+1)).get (some false) = atPos b z k := by
        rw [unchanged]; unfold Head.shift atPos; simp only [move]; congr 1; omega
      exact eq ▸ (show Exec (.act id (some false)) (atPos b z (k+1)) _ 1 from .act)
    exact (Exec.again (by simp [h]) step ih).more (by omega)

variable (b : Base) (s : Store) (o : Bits)
theorem backView (i : Nat) :
    Exec back (view n b s o i) (view n b s o 0) (2*i+1) :=
  rewind b (sheet n b s o) (homeAt b s o) i

theorem forward (p : Cell n → Bool) (d : Nat)
    (h : ∀ i, i ≤ d → p (view n b s o i).get = decide (i < d)) :
    Exec (seek p) (view n b s o 0) (view n b s o d) (2*d+1) := by
  unfold seek
  suffices ∀ k i, i+k=d → Exec (.loop p (.act id (some true))) (view n b s o i)
      (view n b s o d) (2*k+1) from this d 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro i e; simp at e; subst i
    exact .done (by simp [h d (Nat.le_refl d)])
  | succ k ih =>
    intro i e
    have step : Exec (.act id (some true)) (view n b s o i) (view n b s o (i+1)) 1 := by
      have eq : (view n b s o i).edit (view n b s o i).get (some true) = view n b s o (i+1) := by
        rw [unchanged]; unfold Head.shift view; simp only [move]; congr 1; omega
      exact eq ▸ (show Exec (.act id (some true)) (view n b s o i) _ 1 from .act)
    exact (Exec.again (by rw [h i (by omega)]; simp; omega) step (ih (i+1) (by omega))).more (by omega)

def reach (x : Nat) : Script n := seek (fun a => !hot x a)
def inc (x : Nat) : Script n :=
  .seq (reach x) (.seq (.act (mark x false) (some true)) (.seq (.act (mark x true) none) back))
def clearR (x : Nat) : Script n :=
  .seq (reach x) (.seq (.act (mark x false) none) (.seq back (.act (mark x true) none)))
def emit (v : Bool) : Script n :=
  .seq (seek (fun a => a.out.isSome)) (.seq (.act (write v) none) back)

theorem reachOK (x : Nat) (h : x < n) :
    Exec (reach x) (view n b s o 0) (view n b s o (s x)) (2*s x+1) := by
  apply forward
  intro i l
  apply Bool.eq_iff_iff.mpr; simp [regAt b s o i x h]; omega
theorem eraseOK (x : Nat) (dir : Dir) :
    Exec (.act (mark x false) dir) (view n b s o (s x))
      ⟨erased n b s o x,move (b.at0+s x) dir⟩ 1 := by
  have eq : (view n b s o (s x)).edit (mark x false (view n b s o (s x)).get) dir =
      (⟨erased n b s o x,move (b.at0+s x) dir⟩ : Head (Cell n)) := by
    rw [← erase]; rfl
  rw [← eq]; exact .act
theorem restoreOK (x i : Nat) :
    Exec (.act (mark x true) none) (atPos b (erased n b s o x) i)
      (view n b (putR s x i) o i) 1 := by
  have eq : (atPos b (erased n b s o x) i).edit
      (mark x true (atPos b (erased n b s o x) i).get) none = view n b (putR s x i) o i := by
    unfold Head.edit atPos Head.get view
    simp only [restore,move]
  rw [← eq]; exact .act

theorem incOK (x : Nat) (h : x < n) :
    Exec (inc x) (view n b s o 0) (view n b (putR s x (s x+1)) o 0) (4*s x+6) := by
  have a : Exec (.act (mark x false) (some true)) (view n b s o (s x))
      (atPos b (erased n b s o x) (s x+1)) 1 := by
    have e := eraseOK (n:=n) b s o x (some true)
    rw [show move (b.at0+s x) (some true) = b.at0 + ↑(s x+1) from by simp [move,Int.add_assoc]] at e
    exact e
  exact (Exec.seq (reachOK b s o x h) (.seq a (.seq (restoreOK _ _ _ _ _)
    (backView _ _ _ _)))).more (by omega)
theorem clearOK (x : Nat) (h : x < n) :
    Exec (clearR x) (view n b s o 0) (view n b (putR s x 0) o 0) (4*s x+4) := by
  have a := rewind b (erased n b s o x) (fun i => homeAt (n:=n) b s o i) (s x)
  exact (Exec.seq (reachOK b s o x h) (.seq (eraseOK b s o x none)
    (.seq a (restoreOK b s o x 0)))).more (by omega)
theorem emitOK (v : Bool) :
    Exec (emit v) (view n b s o 0) (view n b s (o++[v]) 0) (4*o.length+3) := by
  have a := forward b s o (n:=n) (fun a => a.out.isSome) o.length (by intro i _; apply Bool.eq_iff_iff.mpr; simp)
  have t : Exec (.act (write v) none) (view n b s o o.length)
      (view n b s (o++[v]) o.length) 1 := by rw [← append]; exact .act
  exact (Exec.seq a (.seq t (backView _ _ _ _))).more (by omega)
end Steal.Single
