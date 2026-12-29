import WeightedAdditive.LongCost
open Finset
open scoped Classical
noncomputable section
namespace WA.LongExample
open N
theorem longFailure (C cutoff : ℕ) :
    ∃ q b : ℕ, cutoff < q ∧ 0 < q ∧ Fintype.card (N q b) = q^5 ∧
      let Q := graph q b
      let x : N q b := v 0
      let y : N q b := v (Fin.last (q+1))
      Connected Q ∧ dist Q x y = (q:ℝ)+1 ∧
      (∃ F P, Initialized Q F (q^2) ∧ #P = q^7 ∧ (x,y) ∈ P ∧
        ∀ D : N q b × N q b → Ed (N q b),
          (∀ p ∈ P, D p = ∅ ∨ ∃ i ≤ 1, ∃ Z, Path Q F p.1 p.2 (dist Q p.1 p.2) i (D p) Z) →
          ∀ i A Z, Path Q (F ∪ P.biUnion D) x y (dist Q x y) i A Z → q < i) ∧
      (∃ O, HasTrees Q O) ∧
      ∀ O, HasTrees Q O →
        (C:ℝ)*(q:ℝ)^7 <
          (bern (N q b) (rate ((q^2)^2) (q^5))).avg (fun R => (#(O R):ℝ)) := by
  obtain ⟨q,b,lt,hq,hc,sz,hb,big⟩ := scales C cutoff
  obtain ⟨P,np,hp,other⟩ := demands hq big
  obtain ⟨F,inc,hf⟩ := init (q := q) (b := b)
  exact ⟨q,b,lt,hq,card.trans sz,connected,distance,⟨F,P,hf,np,hp,
    fun D h _ _ _ p => persists hq other inc D h p⟩,trees_exist _,fun _ h => excess hq hc hb h⟩


end WA.LongExample
