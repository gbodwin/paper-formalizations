import Boundary

open Finset
open scoped Classical
noncomputable section
namespace WA.Neighborhood
variable {V : Type} [Fintype V] {G : Graph V} {S : V → Finset V} {d i : ℕ}
  {x y : V} {a : ℝ} {A : Ed V} {Z : Finset V}

/-- The same indices enumerate the exact omitted edges in strictly increasing
tail-distance order, have the two distance orientations on page 5, and
give the corrected count in the forward or reversed direction. -/
theorem oriented (pick : Picks G d S) (hd : 0 < d) (hi : 0 < i)
    (p : Path G (selected S) x y a i A Z) (tight : Tight G x y a) :
    ∃ u v l, Chain G (selected S) x y a i Z u v l ∧
      (range i).image (fun j => s(u j,v j)) = A \ selected S ∧
      #(A \ selected S) = i ∧
      (∀ j < i, Can G G.E (v j) y (a-l j-weights G u v j)) ∧
      (∀ j < i, dist G x (u j) = l j ∧
        dist G x (u j) < dist G x (v j) ∧ dist G (v j) y < dist G (u j) y) ∧
      (∀ j k, j < k → k < i → dist G x (u j) < dist G x (u k)) ∧
      (Counts G S u v i d Z ∨ Counts G S (v ∘ flipAt i) (u ∘ flipAt i) i d Z) := by
  obtain ⟨u,v,l,h,inv,back⟩ := inventory p
  have label (j : ℕ) (hj : j < i) : dist G x (u j) = l j := by
    have lb := tight _ ((exactRoute ⟨_,h.before j hj⟩).add (h.after j hj))
    exact le_antisymm (h.before j hj).lower (by linarith)
  refine ⟨u,v,l,h,inv,p.exactCost tight,back,?_,?_,?_⟩
  · intro j hj
    have e := (h.edges j hj).2.2.1
    have pos : 0 < weights G u v j := G.pos _ e
    have lb := tight _ ((exactRoute ⟨_,(h.before j hj).add (Can.edge e e)⟩).add (back j hj))
    have rb := tight _ ((h.before j hj).add (exactRoute ⟨_,h.after j hj⟩))
    exact ⟨label j hj,by linarith [label j hj],by linarith [(back j hj).lower]⟩
  · intro j k hj hk
    rw [label j (hj.trans hk),label k hk]
    exact h.increase hj hk
  rcases lemma3 (weights G u v) hi with m₁|m₂
  · exact .inl (count pick hd h tight m₁)
  exact .inr (count pick hd (h.backwards back) (fun _ e => tight _ e.rev)
    (m₂.trans_le (Nat.mul_le_mul_left _ (postFlip u v G i))))

end WA.Neighborhood
