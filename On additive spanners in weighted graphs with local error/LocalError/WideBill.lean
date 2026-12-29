import LocalError.WidePacked
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph DP Ordered Bits Meter TwoDP
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
    {j : ℕ} {vs : List V}

def wide_trial (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) : Bill :=
  if wide_completed vs f then
    (columns G vs w univ 0 (wide_picked vs f.1)).plus (columns G vs w (seed G vs w d) k (wide_picked vs f.2))
  else ⟨0,0⟩

theorem wide_trial_ok (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) :
    Bill.ok (Fintype.card V-1) (Raised.wide_one N.G vs w d k f).slots (wide_trial N.G vs w d k f) := by
  have he : vs.toFinset = univ := by ext;simp [hv]
  rw [(wide_one_spec N.G hd he w d k f).2.2.1,wide_trial]
  split
  · exact Bill.merge (columns_ok hv hd w _ _ _) (columns_ok hv hd w _ _ _)
  · simp [Bill.ok]

def wide_stack (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) :=
  count univ fun i => count univ fun a => wide_trial G vs w (r^2) (Fintype.card V/r^4) (f i a)

theorem wide_stack_ok (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) :
    Bill.ok (Fintype.card V-1) (Raised.wide_execute N.G vs w r f).slots (wide_stack N.G vs w r f) := by
  let F := fun i a => Raised.wide_one N.G vs w (r^2) (Fintype.card V/r^4) (f i a)
  have hc := combine_spec fun i => combine (F i)
  have hi (i) := combine_spec (F i)
  unfold Raised.wide_execute
  rw [hc.2.2]
  simp_rw [fun i => (hi i).2.2]
  exact sum_ok fun i => sum_ok fun a => wide_trial_ok hv hd w _ _ (f i a)

variable {n q : ℕ}
def wide_packedBill (L : Table n) (j q : ℕ) (f : Packed n j q) :=
  match (DP.decode (stackCode n ((fifth n)^2) j) q f).1 with
  | none => (⟨0,0⟩ : Bill)
  | some g => wide_stack (graph L) (List.finRange n) (weight L) (fifth n) g

theorem wide_packedBill_ok (L : Table n) (hc : clean L = true) (f : Packed n j q)
    {o : Outcome n} (ho : wide_packed L j q f = some o) :
    Bill.ok (n-1) o.result.slots (wide_packedBill L j q f) := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  rw [wide_packed,ite_eq_left hc] at ho
  unfold wide_packedBill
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
    have hb := wide_stack_ok (N := model L hc) List.mem_finRange (List.nodup_finRange n)
      (weight L) _ g
    rw [Fintype.card_fin] at hb
    exact hb
end LocalError.Raised
