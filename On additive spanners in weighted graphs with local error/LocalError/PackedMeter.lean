import LocalError.StackMeter
namespace LocalError.Meter
open Finset DP Ordered TwoDP Bits Bernoulli
variable {n j q : ℕ}

def packedBill (L : Table n) (j q : ℕ) (f : Packed n j q) :=
  match (DP.decode (stackCode n ((fifth n)^2) j) q f).1 with
  | none => (⟨0,0⟩ : Bill)
  | some g => stack (graph L) (List.finRange n) (weight L) (fifth n) g

theorem packedBill_ok (L : Table n) (hc : clean L = true) (f : Packed n j q)
    {o : Outcome n} (ho : packed L j q f = some o) :
    Bill.ok (n-1) o.result.slots (packedBill L j q f) := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  rw [packed,ite_eq_left hc] at ho
  unfold packedBill
  dsimp only at ho
  cases h : (DP.decode (stackCode n ((fifth n)^2) j) q f).1 with
  | none =>
    rw [h] at ho
    simp only [Option.some.injEq] at ho
    subst o
    simp [Bill.ok]
  | some g =>
    rw [h] at ho
    simp only [Option.some.injEq] at ho
    subst o
    have hb := stack_ok (N := model L hc) List.mem_finRange (List.nodup_finRange n)
      (weight L) _ g
    rw [Fintype.card_fin] at hb
    exact hb

/-- Project a single digit of one packed label by quotient and remainder. -/
def digit (m i x : ℕ) := x / m^i % m

theorem digit_code {m k : ℕ} (x : Fin (m^k)) (i : Fin k) :
    (finFunctionFinEquiv.symm x i).val = digit m i.val x.val := rfl

def pairCode (n d j : ℕ) (x : Fin (stackSize n d j)) (i : Fin j) (a : Fin blocks) :=
  let t := labels n (Fintype.card (Fin n)) (6*d) * labels n (d*1) 6
  digit t a.val (digit (t^blocks) i.val x.val)

theorem first_code {d : ℕ} (x : Fin (stackSize n d j)) (i : Fin j) (a : Fin blocks)
    (u : Fin (horizon (Fintype.card (Fin n)) (Fintype.card (Fin n)) (6*d))) (v : Fin n) :
    let t := Fintype.card (Fin n)
    (((stackCode n d j).symm x i a).1 u v).val =
      digit t v.val (digit (t^n) u.val (pairCode n d j x i a / labels n (d*1) 6)) := by
  rfl

theorem second_code {d : ℕ} (x : Fin (stackSize n d j)) (i : Fin j) (a : Fin blocks)
    (u : Fin (horizon (Fintype.card (Fin n)) (d*1) 6)) (v : Fin n) :
    (((stackCode n d j).symm x i a).2 u v).val =
      digit (d*1) v.val (digit ((d*1)^n) u.val (pairCode n d j x i a % labels n (d*1) 6)) := by
  rfl
end LocalError.Meter
