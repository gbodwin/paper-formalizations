import TrialWire
namespace GraphRegularity.Gate.Trial.Box
variable {A : Type}
inductive Count (P : Box A A) where
  | ready (r i : ℕ) (a : A)
  | body (r i : ℕ) (s : P.S)
  | done (i : ℕ) (a : A)
def repeatK (P : Box A A) : Box (ℕ × A) (ℕ × A) where
  S := Count P
  start a := .ready a.1 0 a.2
  step
    | .ready 0 i a => some (.done i a)
    | .ready (r+1) i a => some (.body r i (P.start a))
    | .body r i s => match P.step s with
      | some t => some (.body r i t)
      | none => (P.out s).map (.ready r (i+1))
    | .done .. => none
  out
    | .done i a => some (i,a)
    | _ => none
def repeatTime (r k : ℕ) := r*(k+2)+1
theorem repeatT {P : Box A A} {k r : ℕ} (f : ℕ → A) (h : ∀ i, i < r → P.Runs k (f i) (f (i+1))) :
    (repeatK P).Runs (repeatTime r k) (r,f 0) (r,f r) := by
  suffices u : ∀ t i, i+t=r → Within (repeatK P).step (repeatTime t k)
      (Count.ready t i (f i)) (.done r (f r)) from ⟨_,u r 0 (by omega),rfl,rfl⟩
  intro t
  induction t with
  | zero => intro i l;rw [show i=r by omega,repeatTime,zero_mul,zero_add];exact .one rfl
  | succ t ih =>
    intro i l
    obtain ⟨s,a,b,c⟩ := h i (by omega)
    have v := a.lift (g:=(repeatK P).step) (Count.body t i)
      (by intro x y e;simp only [repeatK,e])
    rw [show repeatTime (t+1) k = k+(repeatTime t k+1)+1 by unfold repeatTime;ring]
    exact .cons rfl (v.trans (.cons (by simp [repeatK,b,c]) (ih (i+1) (by omega))))
end GraphRegularity.Gate.Trial.Box
