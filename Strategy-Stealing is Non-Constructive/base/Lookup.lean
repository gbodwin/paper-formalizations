import Count
namespace Steal.Single
open Code
variable {a : Table} {b : Base} {s : Store} {k x y z i j d p N U : Nat}

def addr (n x y : Nat) := n+1+x*(n*2)+y*2
theorem Prefix.pair (h : Prefix b a) (i j : Fin a.n) :
    b.read (addr a.n i.val j.val) = some (a.data i j == 1) ∧
    b.read (addr a.n i.val j.val+1) = some (a.data i j == 2) := by
  let f := fun x y => [a.data x y == 1,a.data x y == 2]
  let row := fun x => (List.finRange a.n).flatMap (f x)
  have len (x) : (row x).length = a.n*2 := by
    unfold row; rw [Tapes.flatten_len _ _ 2 (fun _ => rfl),List.length_finRange]
  obtain ⟨r,u⟩ := Tapes.seek row _ len i []
  rw [List.append_nil] at u
  obtain ⟨t,v⟩ := Tapes.seek (f i) 2 (fun _ => rfl) j r
  have off : a.bits.drop (a.n+1) = (List.finRange a.n).flatMap row := by
    have dr (l : Bits) : (List.replicate a.n true ++ l).drop a.n = l := by simp
    rw [Table.bits,← List.drop_drop,dr]
    rfl
  have eq : a.bits.drop (addr a.n i.val j.val) = f i j ++ t := by
    rw [addr,← List.drop_drop,← List.drop_drop,off,u]
    exact v
  have get (k : Nat) := congrArg (fun l : Bits => l[k]?) eq
  simp only [List.getElem?_drop] at get
  exact ⟨h _ _ (get 0),h _ _ (get 1)⟩

def twice (x : Nat) := Op.inc x ;;ₛ .inc x
theorem two (b : Base) (s : Store) (x : Nat) :
    Run b (twice x) s (putR s x (s x+2)) [] 2 := by
  simpa [twice,Nat.add_assoc] using (Run.seq (Run.inc (b:=b) (s:=s) (x:=x)) (Run.inc (x:=x)))

def line (p i d : Nat) := counted i d (twice p)
theorem lineOK (b : Base) (t : Store) (hi : t i = 0) (hd : t d = N)
    (pi : p ≠ i) (di : d ≠ i) (dp : d ≠ p) :
    Run b (line p i d) t (putR t p (t p+N*2)) [] (N*4+2) :=
  addTimes pi di dp hi hd (fun s _ => two b s p)

def address (k : Nat) :=
  let x := k+1; let y := k+2; let d := k+3; let p := k+4; let i := k+5; let j := k+6
  scan p (.less p d) ;;ₛ .inc p ;;ₛ counted i x (line p j d) ;;ₛ line p i y

def addrCost : Poly := .add (.mul .var (.add (.mul .var (.c 4)) (.c 10))) (.c 6)
theorem addressOK (b : Base) (hd : s (k+3)=N) (hx : s (k+1)<N) (hy : s (k+2)<N)
    (hp : s (k+4)=0) (hi : s (k+5)=0) (hj : s (k+6)=0) :
    Run b (address k) s (putR s (k+4) (addr N (s (k+1)) (s (k+2)))) [] (addrCost.atN N) := by
  have start := scanOK (b:=b) (g:=.less (k+4) (k+3)) (N:=N) hp
    (by intro i _; simp [Test.holds,other _ (k+4) _ (k+3) (by omega),hd])
  let t := putR s (k+4) (N+1)
  have step : Run b (.inc (k+4)) (putR s (k+4) N) t [] 1 := by
    simpa [t] using (Run.inc (b:=b) (s:=putR s (k+4) N) (x:=k+4))
  have rows := addTimes (b:=b) (x:=k+4) (y:=k+1) (i:=k+5) (d:=N*2)
    (a:=line (k+4) (k+6) (k+3)) (K:=N*4+2) (s:=t) (N:=s (k+1))
    (by omega) (by omega) (by omega) (by simp [t,putR,hi]) (by simp [t,putR])
    (by
      intro v hv
      apply lineOK b v _ _ (by omega) (by omega) (by omega)
      · rw [hv _ (by omega) (by omega)]; simp [t,putR,hj]
      · rw [hv _ (by omega) (by omega)]; simp [t,putR,hd])
  have col := lineOK (p:=k+4) (i:=k+5) (d:=k+2) (N:=s (k+2)) b
    (putR t (k+4) (t (k+4)+s (k+1)*(N*2))) (by simp [t,putR,hi])
    (by simp [t,putR]) (by omega) (by omega) (by omega)
  have run := Run.seq start (.seq step (.seq rows col))
  simp only [t,here,overwrite,List.append_nil] at run
  apply run.more
  simp only [addrCost,Poly.atN]
  have le := Nat.mul_le_mul_right (N*4+2+2) (Nat.le_of_lt hx)
  rw [Nat.mul_add N (N*4) 10]; rw [Nat.mul_add N (N*4+2) 2,Nat.mul_add N (N*4) 2] at le
  omega
end Steal.Single
