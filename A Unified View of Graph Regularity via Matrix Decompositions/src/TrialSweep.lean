import TrialIterate
namespace GraphRegularity.Gate.Trial.Box
variable {A : Type}
abbrev Pair (A : Type) := ℕ × ℕ × A
inductive Sweep (P : Box (Pair A) (Pair A)) where
  | ready (k i : ℕ) (x : A)
  | run (s : P.S)
  | done (i : ℕ) (x : A)
def sweep (P : Box (Pair A) (Pair A)) : Box (ℕ × A) (ℕ × A) where
  S := Sweep P
  start x := .ready x.1 0 x.2
  step
    | .ready 0 i a => some (.done i a)
    | .ready (k+1) i a => some (.run (P.start (i,k,a)))
    | .run s => match P.step s with
      | some t => some (.run t)
      | none => (P.out s).map (fun (i,k,a) => .ready k (i+1) a)
    | _ => none
  out
    | .done i a => some (i,a)
    | _ => none
theorem sweepT {P : Box (Pair A) (Pair A)} {n t : ℕ} (f : ℕ → A)
    (h : ∀ i : Fin n, P.Runs t (i.val,n-(i.val+1),f i.val) (i.val,n-(i.val+1),f (i.val+1))) :
    P.sweep.Runs (repeatTime n t) (n,f 0) (n,f n) := by
  suffices u : ∀ k i, i+k=n → Within P.sweep.step (repeatTime k t)
      (Sweep.ready k i (f i)) (.done n (f n)) from ⟨_,u n 0 (by omega),rfl,rfl⟩
  intro k
  induction k with
  | zero => intro i e;rw [show i=n by omega,repeatTime,zero_mul,zero_add];exact .one rfl
  | succ k ih =>
    intro i e
    have g := h ⟨i,by omega⟩
    dsimp only at g
    rw [show n-(i+1)=k by omega] at g
    obtain ⟨s,a,b,c⟩ := g
    have v := a.lift (g:=P.sweep.step) Sweep.run (by intro x y l;simp only [sweep,l])
    rw [show repeatTime (k+1) t = t+(repeatTime k t+1)+1 by unfold repeatTime;ring]
    exact .cons rfl (v.trans (.cons (by simp [sweep,b,c]) (ih (i+1) (by omega))))
end GraphRegularity.Gate.Trial.Box
