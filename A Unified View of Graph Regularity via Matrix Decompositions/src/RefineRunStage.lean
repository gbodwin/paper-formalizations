import RefineRunAgreement

open Finset
namespace GraphRegularity.RefineRun
open GraphRegularity.Uniform
variable {V J : Type} [Fintype V] {n l : ℕ} [DecidableEq J]

/-- Each external oracle invocation carries a fixed tariff U. -/
def reply (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (R : Table V)
    (f : V → J) (b : J × J) : Measured (Cut V × ℚ) :=
  let X := localQuery e R f b
  let C := q X.1
  let y := readCut X.1 C
  ((C,y.1),X.2+y.2+U)

theorem reply_cost (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (R : Table V)
    (f : V → J) (b : J × J) :
    (reply e q U R f b).2 = let m := Fintype.card V; m*m*10+(m*m*6+1)+U := by
  unfold reply
  dsimp only
  rw [local_cost,read_cost]

def weak (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (α : ℚ) (f : V → J) : Measured (Cut V × ℚ) :=
  let R := residual e A α f
  let C := q R.1
  let y := readCut R.1 C
  ((C,y.1),R.2+y.2+U)

def strong [Fintype J] (e : V ≃ Fin n) (u : J ≃ Fin l) (q : Table V → Cut V) (U : ℕ)
    (A : Table V) (α : ℚ) (f : V → J) : Measured ((J × J → Cut V) × ℚ) :=
  let R := residual e A α f
  let B := tab (pairs u) (reply e q U R.1 f)
  let y := addUp (fun b => load (fun k => (B.1 k).2) b)
  ((fun b => (B.1 b).1,y.1),R.2+B.2+y.2)

def weakCost (m U : ℕ) := base m+(m*m*6+1)+U
def strongCost (m k U : ℕ) := base m+k*k*(m*m*10+(m*m*6+1)+U+3)+k*k*2

theorem weak_cost (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (α : ℚ) (f : V → J) :
    (weak e q U A α f).2 = weakCost (Fintype.card V) U := by
  unfold weak
  dsimp only
  rw [residual_cost,read_cost]
  rfl

theorem strong_cost [Fintype J] (e : V ≃ Fin n) (u : J ≃ Fin l) (q : Table V → Cut V)
    (U : ℕ) (A : Table V) (α : ℚ) (f : V → J) :
    (strong e u q U A α f).2 = strongCost (Fintype.card V) (Fintype.card J) U := by
  unfold strong
  dsimp only
  rw [residual_cost,tab_cost _ _ (reply_cost _ _ _ _ _)]
  simp [strongCost,addUp,load,Prod.snd_sum]

variable {A : Table V} {G : Graph V} {α : ℚ} {q : Table V → Cut V} {Q : Mat V → Cut V}
theorem weak_eq (hg : lift A = G.adj) (hp : 0 < α) (impl : ∀ D, q D = Q (lift D))
    (e : V ≃ Fin n) (U : ℕ) (P : State V) [DecidableEq P.J] :
    let W := weak e q U A α P.f
    W.1.1 = singleAsk G α Q P ∧ (W.1.2:ℝ) = singleAmount G α Q P := by
  let R := (residual e A α P.f).1
  have r : lift R = err G α P := residual_eq hg hp e _
  have c : q R = singleAsk G α Q P := by rw [impl,r]; rfl
  refine ⟨c,?_⟩
  change ((readCut R (q R)).1:ℝ) = _
  rw [read_eq,r,c]
  rfl

theorem strong_eq (hg : lift A = G.adj) (hp : 0 < α) (impl : ∀ D, q D = Q (lift D))
    (e : V ≃ Fin n) (U : ℕ) (P : State V) [DecidableEq P.J] (u : P.J ≃ Fin l) :
    let W := strong e u q U A α P.f
    W.1.1 = ask G α Q P ∧ (W.1.2:ℝ) = amount G α Q P := by
  let R := (residual e A α P.f).1
  have r : lift R = err G α P := residual_eq hg hp e _
  have g (b : P.J × P.J) : (reply e q U R P.f b).1.1 = ask G α Q P b ∧
      ((reply e q U R P.f b).1.2 : ℝ) = |rect (err G α P) (cells P.f (ask G α Q P) b)| := by
    let D := (localQuery e R P.f b).1
    have hh : lift D = localMat (err G α P) P.f b := by unfold D; rw [masked_eq,r]
    have c : q D = ask G α Q P b := by rw [impl,hh]; rfl
    refine ⟨c,?_⟩
    change ((readCut D (q D)).1:ℝ) = _
    rw [read_eq,hh,c,locality]
    rfl
  constructor
  · funext b
    unfold strong
    dsimp only
    rw [tab_eq]
    exact (g b).1
  · simp only [strong,addUp,load,Prod.fst_sum,Rat.cast_sum,tab_eq,amount,tests]
    exact sum_congr rfl fun b _ => (g b).2

end GraphRegularity.RefineRun
