import TrialWire
namespace GraphRegularity.Gate.Trial
open Addr Machine Cost
variable {n b w a d : ℕ} {r : Bank} {e : Env} {i j : Fin n} {z : Reg}
def array (w : ℕ) (l : List ℚ) (A : MatrixQ n) (t : Store) := table w l ++ (mcode w A ++ t)
def anchor : ℕ → ℕ → Cmd
  | a,0 => Launch.ptr a
  | a,d+1 => anchor a d ⋉ .add .size .ptr
def place (n a d : ℕ) := Launch.seek a + d*(addCost n+1)
theorem anchorT (h : Ready n r) (a d : ℕ) : Offset r (anchor a d) (place n a d) (a+d*n) := by
  induction d with
  | zero => simp only [place,zero_mul,add_zero];exact Launch.ptrT h a
  | succ d ih =>
    have t := plus r .size (by decide)
    rw [h.hn] at t
    rw [show place n a (d+1)=place n a d+addCost n+1 by unfold place;ring,
      show a+(d+1)*n=a+d*n+n by ring]
    exact ih.seq t
def loadV (a d : ℕ) (z : Reg) := (anchor a d ⋉ .add z .ptr) ⋉ .load
def timeV (n w a d : ℕ) := place n a d+addCost n+1+readTime w (a+d*n+n)+1
theorem before {p l k : ℕ} {u : Cmd} {x : ℚ} {s t : List ℚ} (h : Ready n r)
    (hm : e.mem = table w s ++ table w t) (ho : Offset r u k (l+p))
    (hl : s.length=l) (hx : At t p x) :
    Builds r e w (u ⋉ .load) (k+readTime w (l+p)+1) (.lit x) := by
  have m : e.mem = table w (s++t) := by simp [hm,table]
  have g : At (s++t) (l+p) x := by
    rw [At,List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left];exact hx
  obtain ⟨v,z⟩ := List.getElem?_eq_some_iff.mp g
  rw [← z]
  exact literal h.hp m ho v
theorem loadVT {x : DistQ n} {s t : List ℚ} (h : Ready n r)
    (hm : e.mem = table w s ++ (vcode w x ++ table w t))
    (hl : s.length=a+d*n) (hi : Ref r z i) :
    Builds r e w (loadV a d z) (timeV n w a d) (.lit (x i)) := by
  have l := (anchorT h a d).seq (plus r z hi.ok)
  rw [hi.val] at l
  have g : At (Addr.row x ++ t) i.val (x i) := by
    rw [At,List.getElem?_append_left (by simp [Addr.row])]; exact atRange x i
  apply (before h (w:=w) (s:=s) (by simp [hm,table,vcode]) l hl g).mono
  unfold timeV readTime readCost addCost;gcongr <;> omega
def startM (a d : ℕ) (far : Bool) :=
  if far then anchor a d ⋉ Addr.scale .size else anchor a d
def posM (n a d : ℕ) (far : Bool) := a+d*n+(if far then n*n else 0)
def preM (n a d : ℕ) := place n a d+scaleTime n n+1
def loadM (a d : ℕ) (far : Bool) :=
  (startM a d far ⋉ Addr.scale .i ⋉ .add .j .ptr) ⋉ .load
def timeM (n w a d : ℕ) :=
  preM n a d+(scaleTime n n+addCost n+1)+1+readTime w (a+d*n+n*n+(n*n+n))+1
theorem startT (h : Ready n r) (a d : ℕ) (far : Bool) :
    Offset r (startM a d far) (preM n a d) (posM n a d far) := by
  cases far with
  | true =>
    have l := scaled r .size (by decide) (by decide) h.ht
    rw [h.hn] at l
    exact (anchorT h a d).seq l
  | false =>
    intro e s j
    simp only [posM,Bool.false_eq_true,↓reduceIte,add_zero]
    exact (anchorT h a d e s j).mono (by unfold preM;omega)
theorem loadMT {A : MatrixQ n} {s t : List ℚ} {far : Bool}
    (h : Ready n r) (hm : e.mem = array w s A (table w t))
    (hl : s.length=posM n a d far) (hi : Ref r .i i) (hj : Ref r .j j) :
    Builds r e w (loadM a d far) (timeM n w a d) (.lit (A (i,j))) := by
  have l := (startT h a d far).seq ((scaled r .i hi.ok hi.free h.ht).seq (plus r .j hj.ok))
  rw [h.hn,hi.val,hj.val] at l
  have g : At (Compact.matrix A ++ t) (i.val*n+j.val) (A (i,j)) := by
    rw [At,List.getElem?_append_left (by
      rw [Compact.matrix_len]
      have u := Nat.mul_le_mul_right n (show i.val+1 ≤ n from i.isLt)
      rw [Nat.succ_mul] at u;omega)]
    exact At.flat (fun i => Addr.row fun j => A (i,j)) (x:=i) (by simp [At])
      (by simp [Addr.row]) (atRange (fun j => A (i,j)) j)
  apply (before h (w:=w) (s:=s) (by rw [hm,array,← Compact.matrix_eq];simp [table]) l hl g).mono
  have u : posM n a d far ≤ a+d*n+n*n := by unfold posM;split <;> omega
  unfold timeM readTime readCost scaleTime loopTime addCost
  gcongr <;> omega
end GraphRegularity.Gate.Trial
