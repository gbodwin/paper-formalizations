import BudgetConsumer
namespace CheckTrace
open RestorableShortestPaths Distributed Truncated Blocks DeliveryBudget

variable {n m c bits q d cap : Nat} {J J' : Jobs n bits m} {x : Fin n}
  {a b : Fin n → Shift m q}

def history (J : Jobs n bits m) (d cap : Nat) (a : Fin n → Shift m q)
    (t : Nat) (x : Fin n) :=
  pad cap (RawQueue.send J d cap t a (RawQueue.run J d cap a t) x)

theorem causal (limit : WireLimit n c bits q) (hm : m ≤ n^5)
    (hseed : ∀ i, (J i).seed x = (J' i).seed x)
    (hport : ∀ i, (J i).net x = (J' i).net x)
    (hjob : ∀ i, (J i).source = (J' i).source ∧ (J i).offset x = (J' i).offset x)
    (ha : a x = b x) (t : Nat)
    (hin : ∀ r, r < t → ∀ i, ∀ p ∈ (J i).net x,
      history J d cap a r p.1 = history J' d cap b r p.1) :
    (∀ i, RawQueue.run J d cap a t i x = RawQueue.run J' d cap b t i x) ∧
    history J d cap a t x = history J' d cap b t x := by
  suffices h : ∀ i, RawQueue.run J d cap a t i x = RawQueue.run J' d cap b t i x from
    ⟨h,congrArg (pad cap) (RawQueue.sends_local h ha hjob d cap t)⟩
  induction t with
  | zero => exact hseed
  | succ t ih =>
    have hu := ih (fun r hr => hin r (by omega))
    intro i
    have ht : RawQueue.input J d cap t a (RawQueue.run J d cap a t) i x =
        RawQueue.input J' d cap t b (RawQueue.run J' d cap b t) i x := by
      funext y
      unfold RawQueue.input
      rw [← hport i]
      split
      · next h =>
          obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
          have hy : p.1 = y := by simpa using he
          subst y
          have hh := congrArg (List.filterMap id) (hin t (by omega) i p hp)
          unfold history at hh
          rw [(padded (RawQueue.limits limit hm J d cap t a _ p.1)).2,
            (padded (RawQueue.limits limit hm J' d cap t b _ p.1)).2] at hh
          rw [hh]
      · rfl
    simp only [RawQueue.run,RawQueue.step,ht,tick,hport,hu,ha,(hjob i).1,(hjob i).2]

#print axioms causal
end CheckTrace
