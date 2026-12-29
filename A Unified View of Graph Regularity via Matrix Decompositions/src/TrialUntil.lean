import TrialSwitch
namespace GraphRegularity.Gate.Trial.Box
variable {A B : Type}
inductive Search (P : Box A (B ⊕ A)) where
  | check (k : ℕ) (a : A)
  | run (k : ℕ) (s : P.S)
  | clear (k : ℕ) (b : B)
  | done (y : B ⊕ A)
def search (P : Box A (B ⊕ A)) : Box (ℕ × A) (B ⊕ A) where
  S := Search P
  start a := .check a.1 a.2
  step
    | .check 0 a => some (.done (.inr a))
    | .check (k+1) a => some (.run k (P.start a))
    | .run k s => match P.step s with
      | some t => some (.run k t)
      | none => match P.out s with
        | some (.inl b) => some (.clear k b)
        | some (.inr a) => some (.check k a)
        | none => none
    | .clear (k+1) b => some (.clear k b)
    | .clear 0 b => some (.done (.inl b))
    | .done _ => none
  out
    | .done v => some v
    | _ => none
def searchCost (k t : ℕ) := k*(t+2)+1
variable {P : Box A (B ⊕ A)} {x a : A} {y : B ⊕ A} {t k : ℕ}
theorem startZero (P : Box A (B ⊕ A)) (x : A) :
    P.search.Runs (searchCost 0 t) (0,x) (.inr x) := by
  rw [searchCost,zero_mul,zero_add]
  exact ⟨Search.done _,.one rfl,rfl,rfl⟩
theorem drain (P : Box A (B ⊕ A)) (k : ℕ) (b : B) :
    Within P.search.step (k+1) (Search.clear k b) (.done (.inl b)) := by
  induction k with
  | zero => exact .one rfl
  | succ k ih => exact .cons rfl ih
theorem Runs.stop {b : B} (h : P.Runs t x (.inl b)) (k : ℕ) :
    P.search.Runs (searchCost (k+1) t) (k+1,x) (.inl b) := by
  obtain ⟨s,u,v,e⟩ := h
  have g := u.lift (g:=P.search.step) (Search.run k) (by intro i j a;simp only [search,a])
  rw [show searchCost (k+1) t=t+(searchCost k t+1)+1 by unfold searchCost;ring]
  have z := (drain P k b).mono (show k+1 ≤ searchCost k t by unfold searchCost; nlinarith)
  exact ⟨_,.cons rfl (g.trans (.cons (by simp [search,v,e]) z)),rfl,rfl⟩
theorem Runs.more (h : P.Runs t x (.inr a)) (c : P.search.Runs (searchCost k t) (k,a) y) :
    P.search.Runs (searchCost (k+1) t) (k+1,x) y := by
  obtain ⟨s,u,v,e⟩ := h
  obtain ⟨l,m,r,f⟩ := c
  have g := u.lift (g:=P.search.step) (Search.run k) (by intro i j q;simp only [search,q])
  rw [show searchCost (k+1) t=t+(searchCost k t+1)+1 by unfold searchCost;ring]
  exact ⟨l,.cons rfl (g.trans (.cons (by simp [search,v,e]) m)),r,f⟩
end GraphRegularity.Gate.Trial.Box
