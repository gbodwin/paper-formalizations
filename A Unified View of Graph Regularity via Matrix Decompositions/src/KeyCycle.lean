import KeyDevice
namespace GraphRegularity.Gate.Key
open Machine TableRun
def putTime (n k : ℕ) := Write.time k+(Write.time n+1+1)+1
theorem write (a : Addr.Bank) (m : Store) (g l k t : Rows) (x y : Tape) (z : Bool) :
    Within tick (putTime y.length x.length)
      (.seek a m (row y ++ g) l t (.done x k z))
      (.next a m g l (if z then k else row x ++ k) (if z then t else row y ++ t)) := by
  let v := if z then k else row x ++ k
  have h := (Write.key z x k).lift (g := tick) (.insert a m (row y ++ g) l t z)
    (by intro i j u; simp only [tick,u])
  have f := (Write.candidate z y g t).lift (g := tick) (.putRow a m l v z)
    (by intro i j u; simp only [tick,u])
  exact .exactT (.cons rfl (h.trans (.cons rfl (f.trans (.cons rfl (.refl _))))))

variable {n r b D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n)) (U : Finset (Fin n))
def mem (b : ℕ) (w : DistQ n) (D : ℕ) := Addr.memory (width n b) (data w D)
def atRow (b : ℕ) (w : DistQ n) (D : ℕ) (l : Rows) (L : List (Finset (Fin n))) :=
  State.next (bank n r) (mem b w D) (suffix C U) l (files C b w D U L) (Pool.saved (vs n) L)
def evaluate (n r b : ℕ) := n+1+1+cost n r b+((r*2+1)*per (width n b)+1+1+1)

theorem emit [NeZero n] (h : Input b D w) (X : Finset (Fin n)) (hx : X ⊆ U)
    (l k t : Rows) :
    let x := code C b w D U X
    let a := bank n r
    let m := mem b w D
    Within tick (evaluate n r b) (.next a m (suffix C U)
      (row (mask (vs n) X).reverse ++ l) k t)
      (.seek a m (grid C U X) l t (.next x k [])) := by
  intro x a m
  let e : Addr.Env := ⟨m,grid C U X,[]⟩
  have p := launch a m (suffix C U) l k t (mask (vs n) X)
  rw [show (mask (vs n) X).length = n by simp [mask,vs]] at p
  have g := ((records h (C := C) (U := U) (X := X) (e := e) rfl rfl) []).lift
    (g := tick) (.eval l k t) (by intro i j z; simp only [tick,z])
  rw [show Addr.store e (table (width n b) (vals C U X w D)) =
    ⟨m,grid C U X,table (width n b) (vals C U X w D)⟩ by simp [Addr.store,e]] at g
  have z := (convert _ (allGood C h hx) []).lift (g := tick) (.div a m (grid C U X) l k t)
    (by intro i j v; simp only [tick,v])
  rw [List.append_nil,show (vals C U X w D).length = r*2+1 by simp [vals]] at z
  exact ((Within.exactT p).trans g).trans (.cons rfl (.exactT (z.trans (.cons rfl (.refl _)))))

def rowTime (n r b j : ℕ) := evaluate n r b + checks (size n r b) j 0 + putTime n (size n r b)
theorem round [NeZero n] (h : Input b D w) (X : Finset (Fin n)) (hx : X ⊆ U)
    (l : Rows) (L : List (Finset (Fin n))) (hl : ∀ Y ∈ L, Y ⊆ U) :
    let z := (seen (compareKeys w C D U) X L).1
    Within tick (rowTime n r b L.length)
      (atRow C U b w D (row (mask (vs n) X).reverse ++ l) L)
      (atRow C U b w D l (if z then L else X::L)) := by
  intro z
  let a := bank n r
  let m := mem b w D
  let t := Pool.saved (vs n) L
  have p := emit C U h X hx l (files C b w D U L) t
  have q := (search C U h X hx L hl []).lift (g := tick) (.seek a m (grid C U X) l t)
    (by intro i j v; simp only [tick,v])
  have g := write a m (suffix C U) l (files C b w D U L) t (code C b w D U X) (mask (vs n) X) z
  rw [sizeEq,show (mask (vs n) X).length = n by simp [mask,vs]] at g
  have v := (p.trans q).trans g
  cases eq : z <;> rw [eq] at v <;> exact v
end GraphRegularity.Gate.Key
