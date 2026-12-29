import VFTEmulators.TrueCode
namespace VFTEmulators.Record
open Live Finset Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f d L r : ℕ}

/-- On one event, for every realized collection with the required codegrees,
a record exists covering all families and exposing few actual online trials.
Both the families and their labeling may depend on the whole tape. -/
theorem certificate (X : Input V) (b : ℕ) (hd : 0 < d) (hf : 0 < f)
    (hl : Fintype.card V+1 ≤ 2^L) (hk : k ≤ Fintype.card V)
    (pk : 0 < k) (pl : 0 < L) (pr : 0 < r) :
    ∃ E : Finset (Length.Tape V d k), 2^(9*L)*E.card ≤ Fintype.card (Length.Tape V d k) ∧
      ∀ t ∉ E, ∀ (P J : Type) (B : Finset J) (family : J → Finset P)
        (s : P → Finset (Label (span X f b hd t) k)),
        (∀ j ∈ B, (family j).Nonempty) →
        (∀ j ∈ B, Spread (cost f r L) (8*k) (family j) s) →
        (∀ j ∈ B, ∀ p ∈ family j, (s p).card ≤ k) →
        B.card < 2^r →
        ∃ C ∈ book V f k L (span X f b hd t).card,
          (∀ j ∈ B, ∃ p ∈ family j, ∀ x ∈ s p,
            edgeOf x ∈ C.1 ∧ (x.2.2 → (edgeOf x,faults X f b hd t (edgeOf x)) ∈ C.2)) ∧
          (∀ i : Fin k, accurate X f k b (full hd t) (t i) C) ∧
          ∀ i : Fin k, (offer X f k b (full hd t) (t i) (screen X k C)).card <
            d^i.val*((span X f b hd t).card/(2048*k^2)+12*L) := by
  obtain ⟨E,rare,ok⟩ := simultaneous X b hd hf hl hk
  refine ⟨E,rare,?_⟩
  intro t ht P J B family s pos cap len size
  have sm := fun e (he : e ∈ span X f b hd t) => ((actualRecord X f b hd t).witness e he).1
  obtain ⟨C,hC,sub,valid,all⟩ := compress (faults X f b hd t) sm pk pr pl hf B family s pos cap len size
  have trueCode := honest X f b hd t sub valid
  exact ⟨C,hC,all,trueCode,fun i => ok t ht _ (Dual.graph_order _) C hC i (trueCode i)⟩

theorem toBudget {m n a D : ℕ} (big : 16384*k^2*L ≤ m)
    (tested : n < D*(m/(2048*k^2)+12*L)) (charge : a ≤ 4*n) :
    16*k^2*a ≤ m*D := by
  have h := Nat.div_mul_le_self m (2048*k^2)
  have room : 64*k^2*(m/(2048*k^2)+12*L) ≤ m := by
    nlinarith only [h,big,show 0 ≤ m by omega]
  nlinarith only [Nat.mul_le_mul_right D room,
    Nat.mul_le_mul_left (16*k^2) charge,Nat.mul_le_mul_left (64*k^2) tested.le]
end
end VFTEmulators.Record
