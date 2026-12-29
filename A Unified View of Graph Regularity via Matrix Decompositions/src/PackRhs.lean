import PackCount
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
open LP
def writeCount := copies .i zero Addr.one ⋉ .save
def countTime (n b : ℕ) :=
  let w := Wd n b
  let k := Expr.width (Rank.ops n) b
  sumTime b (cap n w) (cap n w)+saveTime w k+1
theorem writeT {m : ℕ} (h : Loop n r) (hq : r .q = m) (le : m ≤ b) :
    Emit A d (Wd n b) r writeCount (countTime n b) [m] := by
  intro s
  let w := Wd n b
  let k := Expr.width (Rank.ops n) b
  have eq : Expr.width k 0 + 1 = w := by simp [Expr.width,w,Wd,Rank.precision,k]
  have hm : (env A d w s).mem = table w (cells (Rank.data A d)) := rfl
  have f := totalQ .i hq (by decide) h.hi (zeroT h.toReady hm)
    (fun _ => Expr.lit 1) (k:=cap n w) (a:=Addr.one)
    (fun j => oneT (h.toReady.set .i j.val (by decide) (by decide) (by decide)) hm)
  have v := collectBudget (n:=m) (b:=0) (k:=0) (fun _ => Expr.lit 1)
    (fun _ => ⟨WL.oneBit,le_rfl⟩)
  have len : (Machine.collect (fun _ : Fin m => Expr.lit 1)).ops ≤ k := by
    refine v.2.trans ?_
    unfold k Expr.width
    simp;omega
  have e : (Machine.collect (fun _ : Fin m => Expr.lit 1)).value = m := by
    simp [collected,Expr.value]
  have p := saveT r (env A d w s) v.1 len
  dsimp only at p
  rw [eq,e] at p
  have u := f []
  rw [List.append_nil] at u
  have t := (u.seq p).mono (show _ ≤ countTime n b by
    change sumTime m (cap n w) (cap n w)+saveTime w k+1 ≤
      sumTime b (cap n w) (cap n w)+saveTime w k+1
    unfold sumTime eachTime addCost loopTime
    gcongr)
  simpa only [table,List.flatMap_cons,List.flatMap_nil,List.append_nil] using! t
def index (g : Guess n) (s : Bool) := if s then g.i else g.j
def volume (g : Guess n) (s : Bool) := if s then g.a else g.b
def law (s : Bool) := join (join (anchor s) (Addr.one ⋉ .save)) (join (mass s) writeCount)
def lawTime (n b : ℕ) := both (both (length n b) (slot n b)) (both (length n b) (countTime n b))
def roots (n : ℕ) (s : Bool) : List (Row n) := [.inr (.inr (s,true)),.inr (.inr (s,false))]
def bank (n i v : ℕ) := put (put (fresh n) .p i) .q v
theorem lawT (g : Guess n) (s : Bool) (hd : W d ≤ b) (hv : volume g s ≤ b) :
    Emit A d (Wd n b) (bank n (index g s).val (volume g s)) (law s) (lawTime n b)
      ((roots n s).flatMap (line d g)) := by
  have h := ((loopReady n).set .p (index g s).val (.inl rfl)).set .q (volume g s) (.inr rfl)
  have v := (anchorT (A:=A) (b:=b) (d:=d) h g s (by simp [put,index])).joinT
    ((c1 h.toReady).save (enough n _))
  have u := (massT (A:=A) h g s hd).joinT (writeT h (m:=volume g s) (by simp [put]) hv)
  simpa only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,line,rhs,volume,apply_ite (Nat.cast : ℕ → ℚ)] using!
    v.joinT u
end GraphRegularity.Gate.Pack
