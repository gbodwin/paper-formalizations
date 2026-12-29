import OrbitField
import OrbitPivot
namespace GraphRegularity.Gate.Orbit
open Machine Addr Cost
variable {n j b : ℕ} {P : ℚ} {p : DistQ n} {e : Env}
def result (s : Bool) (j : ℕ) (P : ℚ) (p : DistQ n) :=
  if s then scaledQ P j p else blendQ p j
def code (s : Bool) := each .i (transform s ⋉ .save)
def bill (n w : ℕ) (s : Bool) := eachTime n (work n w s+saveTime w (adjOps n)+1)
theorem applyT (hn : n ≤ b) (hj : j ≤ b) (hp : WL.Sized b p) (hP : Bits b (P:ℝ))
    (hm : e.mem = input (precision n b) j P p) (s : Bool) :
    let w := precision n b
    Runs (code s) (bill n w s) (fresh n) e [] (fresh n) (store e (vcode w (result s j P p))) [] := by
  intro w
  rw [vcode_eq]
  unfold code bill
  apply batch (n:=n) (r:=fresh n) .i rfl (by decide) rfl
  intro i t
  have h := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
  have a := transformT (i:=i) (e:=store e t) h hm ⟨rfl,by decide,by decide⟩ s
  have small : Expr.Small b (formula s j P p i) := by
    cases s
    · exact ⟨WL.mix_small hn hj hp i,WL.natBit hj,WL.oneBit⟩
    · exact (WL.scale_ok hn hj hp hP i).1
  have size : (formula s j P p i).ops ≤ adjOps n := by
    cases s <;> simp [formula,WL.scaledE,WL.mixE,WL.flat,Expr.ops,adjOps]
  have eq : result s j P p i = (formula s j P p i).value := by cases s <;> rfl
  rw [eq]
  exact commit a small size

def value (i : ℕ) := read i ⋉ .save
def spent (n w i : ℕ) := cost w i+saveTime w (adjOps n)+1
theorem constant {i : ℕ} {x : ℚ} {xs : List ℚ} (hm : e.mem = table (precision n b) xs)
    (a : At xs i x) (h : Bits b (x:ℝ)) :
    let w := precision n b
    Runs (value i) (spent n w i) (fresh n) e [] (fresh n) (store e (record w x)) [] :=
  commit (readT (loopReady n).toReady hm a) h (Nat.zero_le _)
def scaleCode := code true ⋉ value 1 ⋉ value 0
def scaleCost (n w : ℕ) := bill n w true+(spent n w 1+spent n w 0+1)+1
theorem scaleT (hn : n ≤ b) (hj : j ≤ b) (hp : WL.Sized b p) (hP : Bits b (P:ℝ)) :
    let w := precision n b
    let m := input w j P p
    Runs scaleCode (scaleCost n w) (fresh n) ⟨m,[],[]⟩ [] (fresh n)
      ⟨m,[],head w (scaledQ P j p)⟩ [] := by
  intro w m
  have h := applyT hn hj hp hP (e:=⟨m,[],[]⟩) rfl true
  have d : Bits b ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
  let l := fields n j P ++ Addr.row p
  have a := constant (n:=n) (xs:=l) (e:=store ⟨m,[],[]⟩ (vcode w (result true j P p))) (i:=1)
    (x:=1) (b:=b) rfl rfl WL.oneBit
  have c := constant (n:=n) (xs:=l) (e:=store (store ⟨m,[],[]⟩ (vcode w (result true j P p)))
    (record w 1)) (i:=0) rfl rfl d
  simpa only [store,List.append_nil,head,table_cons,List.append_assoc,
    show table w []=[] from rfl,List.nil_append] using! h.seq (a.seq c)
end GraphRegularity.Gate.Orbit
