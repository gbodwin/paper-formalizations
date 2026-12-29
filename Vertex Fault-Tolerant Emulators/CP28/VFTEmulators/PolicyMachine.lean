import VFTEmulators.PolicyGate

namespace VFTEmulators.Policy
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}

variable (Y : Live.Input V) (f : ℕ) (w : Coins V d)
local notation "N" => Fintype.card V

def setup (n b : ℕ) := 128*(1+n*n)^2 + 128*(b+1)
def upkeep (n : ℕ) := 256*(1+n*n)^2
def pairTick (b : ℕ) := 32+2*b
def edgeBound (n b : ℕ) := upkeep n + ((n+1)*(Finder.queryBound n 5+2)+5) + n*n*pairTick b
def scanBound (n b : ℕ) := setup n b + n*n*edgeBound n b

def meter (b : ℕ) (z : State V × ℕ) (e : Sym2 V) : State V × ℕ :=
  let r := check Y (4*f) z.1 e
  let a := z.2 + (upkeep N + r.2)
  match r.1 with
  | none => (z.1,a)
  | some F =>
    let l := z.1.1 ++ [e]
    let J := pairs d (Input.toss w) l (orientation e).1 (orientation e).2 F
    ((l,insert e z.1.2 ∪ J),a + ∑ _p : V × V, pairTick b)

theorem metered (b : ℕ) (z : State V × ℕ) (e : Sym2 V) :
    (meter Y f w b z e).1 = (fast Y).next (4*f) w z.1 e ∧
    (meter Y f w b z e).2 ≤ z.2 + edgeBound N b := by
  have small := check_time Y (4*f) z.1 e
  unfold meter Input.next Input.step
  dsimp only
  rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul]
  unfold edgeBound
  cases h : (check Y (4*f) z.1 e).1 with
  | none =>
    have no : ¬ ∃ F, (fast Y).rule (4*f) z.1 e F := by
      rintro ⟨F,m⟩
      change (check Y (4*f) z.1 e).1 = some F at m
      rw [h] at m
      contradiction
    rw [dite_eq_right no]
    exact ⟨rfl,by dsimp only;omega⟩
  | some F =>
    have yes : ∃ F, (fast Y).rule (4*f) z.1 e F := ⟨F,h⟩
    have k : (check Y (4*f) z.1 e).1 = some yes.choose := yes.choose_spec
    rw [dite_eq_left yes,Option.some.inj (k.symm.trans h)]
    exact ⟨rfl,by dsimp only;omega⟩

def machine (b : ℕ) := Y.order.foldl (meter Y f w b) (([],∅),setup N b)

theorem realizes (b : ℕ) :
    (machine Y f w b).1.2 = (fast Y).result (4*f) w ∧
    (machine Y f w b).2 ≤ scanBound N b := by
  have h (l : List (Sym2 V)) (z : State V × ℕ) :
      (l.foldl (meter Y f w b) z).1 = l.foldl ((fast Y).next (4*f) w) z.1 ∧
      (l.foldl (meter Y f w b) z).2 ≤ z.2+l.length*edgeBound N b := by
    induction l generalizing z with
    | nil => simp
    | cons e l ih =>
      obtain ⟨m,u⟩ := metered Y f w b z e
      obtain ⟨a,q⟩ := ih (meter Y f w b z e)
      rw [List.foldl_cons,List.foldl_cons,List.length_cons,Nat.succ_mul l.length]
      exact ⟨by rw [a,m],by omega⟩
  have len : Y.order.length ≤ N*N := by simpa [Live.Input.order,schedule] using Dual.graph_order Y.G
  obtain ⟨eq,work⟩ := h Y.order (([],∅),setup N b)
  exact ⟨congrArg Prod.snd eq,work.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)⟩

end
end VFTEmulators.Policy
