import TrialWire
namespace GraphRegularity.Gate.Trial
open Machine Addr LearnRun Cost
def rebuild := Orbit.value 3 ⋉ Orbit.value 2 ⋉ Orbit.value 1 ⋉ Orbit.value 0
def rebuildTime (n w : ℕ) :=
  let t := Orbit.spent n w
  t 3+(t 2+(t 1+t 0+1)+1)+1
theorem rebuildT {n b j : ℕ} (hn : n ≤ b) (hj : j ≤ b) (τ P : ℚ) :
    let w := precision n b
    let h := header w n j τ
    (exec rebuild).Runs (rebuildTime n w) (n,h,[],record w P) (n,h,[],header w n j P) := by
  intro w h
  let e : Env := ⟨h,[],record w P⟩
  let a := store e (record w j)
  let c := store a (record w n)
  let d := store c (record w 1)
  have z : Bits b ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
  have u := Orbit.constant (n:=n) (e:=e) (xs:=Orbit.fields n j τ) (i:=3) (b:=b) rfl rfl (WL.natBit hj)
  have v := Orbit.constant (n:=n) (e:=a) (xs:=Orbit.fields n j τ) (i:=2) (b:=b) rfl rfl (WL.natBit hn)
  have p := Orbit.constant (n:=n) (e:=c) (xs:=Orbit.fields n j τ) (i:=1) (b:=b) rfl rfl WL.oneBit
  have q := Orbit.constant (n:=n) (e:=d) (xs:=Orbit.fields n j τ) (i:=0) (b:=b) rfl rfl z
  apply execT
  simpa only [e,a,c,d,h,store,header,Orbit.fields,table_cons,show table w []=[] from rfl,
    List.append_nil] using! u.seq (v.seq (p.seq q))

def selectQ : Box (ℕ × Store × Store) (ℕ × Store × Store × Store) where
  S := Choose.State
  start x := Choose.beginWith x.1 x.2.1 x.2.2
  step := Choose.step
  out
    | .done n m h y => some (n,m,h,y)
    | _ => none
theorem selectT {n b : ℕ} [NeZero n] {M : MatrixQ n} {P : ℚ} (hm : WL.Sized b M)
    (hP : Bits b (P:ℝ)) (j : ℕ) :
    let w := Choose.width n b j
    let m := mcode w M
    let h := header w n j P
    selectQ.Runs (Choose.time n b j) (n,h,m) (n,m,h,vcode w (chooseQ (order n) M P j).1) :=
  ⟨_,Within.fromRun (Choose.machine hm hP j),rfl,rfl⟩
end GraphRegularity.Gate.Trial
