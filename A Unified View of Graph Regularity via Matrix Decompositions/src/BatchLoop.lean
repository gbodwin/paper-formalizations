import BatchBase
namespace GraphRegularity.Gate.Batch
open Machine PositiveSelector NotesBridge SelectorRun
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
variable {α : Type} {u : Worker α} {k q : ℕ} {f : Frame}
def Writes (u : Worker α) (k : ℕ) (f : Frame) (p : List ℕ) (x : Rows) (q : ℕ) :=
  ∀ (a : Rows) (c : ℕ), Executes u k {f with pos:=p,out:=a,calls:=c} {f with pos:=p,out:=x.reverse ++ a,calls:=c+q}
variable (z : Bool)
theorem iterate {m : ℕ} (i : ℕ) (p : List ℕ) (x : Fin m → Rows)
    (h : ∀ j : Fin m, Writes u k f ((i+j.val)::p) (x j) q) (a : Rows) (c : ℕ) :
    Within (next (loop z u)) (m*(k+1+1)) (.run (.ready {f with pos:=p,out:=a,calls:=c} m i))
      (.run (.ready {f with pos:=p,out:=((List.finRange m).flatMap x).reverse ++ a,calls:=c+m*q} 0 (i+m))) := by
  induction m generalizing i a c with
  | zero =>
    simp only [List.finRange_zero,List.flatMap_nil,List.reverse_nil,List.nil_append,zero_mul]
    exact .exactT (.refl _)
  | succ m ih =>
    have l := (h 0 a c : Within (next u) _ _ _).lift (g:=next (loop z u)) (fun t => .run (.work m t))
      (by intro v w e; rw [next]; simp only [loop,e])
    have g := ih (i+1) (fun j => x j.succ) (by
      intro j
      simpa only [Fin.val_succ,show i+1+j.val=i+(j.val+1) by omega] using h j.succ)
      ((x 0).reverse ++ a) (c+q)
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.reverse_append,
      List.append_assoc,Nat.succ_mul m (k+1+1),add_comm (m*(k+1+1)),Nat.succ_mul m q,show c+(m*q+q)=c+q+m*q by omega]
    rw [show i+(m+1)=i+1+m by omega]
    exact ((Within.cons (f:=next (loop z u)) (x:=Task.run (.ready {f with pos:=p,out:=a,calls:=c} (m+1) i)) rfl l).trans
      (.one rfl)).trans g

theorem cycle {m : ℕ} (p : List ℕ) (x : Fin m → Rows) (hd : dim z f = m)
    (h : ∀ i : Fin m, Writes u k f (i.val::p) (x i) q) :
    Writes (loop z u) (time m k) f p ((List.finRange m).flatMap x) (m*q) := by
  intro a c
  let y := {f with pos:=p,out:=a,calls:=c}
  have eq : setDim z y m = y := by
    rw [← hd]
    cases z <;> rfl
  have t := copyT z u y m 0 0
  simp only [Nat.add_zero,eq] at t
  have g := iterate (u:=u) (f:=f) (k:=k) z 0 p x (by simpa only [zero_add]) a c
  rw [zero_add] at g
  exact t.trans (g.trans (.cons rfl (clearT z u _ m)))
end GraphRegularity.Gate.Batch
