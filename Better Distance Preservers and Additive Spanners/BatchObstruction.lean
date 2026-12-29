import ConsistentRoutes

namespace Better
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem direct_overlay (π : Scheme G) (P : Finset (V × V)) (x y : V)
    (h : (x,y) ∈ P) (adj : G.Adj x y) : s(x,y) ∈ overlay π P := by
  let w := π (x,y)
  have one : w.n ≤ 1 := w.sh (Walk.one (mem_arcs.mpr adj))
  have first : w.w.atV 0 = x := w.w.first
  have last : w.w.atV w.n = y := w.w.last
  have n : w.n = 1 := by
    by_contra bad
    exact adj.ne (first.symm.trans (((congrArg w.w.atV (show 0 = w.n by omega))).trans last))
  have last1 : w.w.atV 1 = y := (congrArg w.w.atV n.symm).trans last
  exact ⟨(x,y),h,0,show 0 < w.n by omega,congrArg₂ (fun a b : V => s(a,b)) first.symm last1.symm⟩

theorem edge_demands (G : SimpleGraph V) :
    ∃ P : Finset (V × V), P.card = G.edgeSet.ncard ∧
      ∀ π : Scheme G, overlay π P = G.edgeSet := by
  classical
  have ex (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e := by
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨(x,y),rfl⟩
  choose f h using ex
  let P := G.edgeFinset.image f
  have inj : Function.Injective f := fun e g eq =>
    (h e).symm.trans ((congrArg (fun p : V × V => s(p.1,p.2)) eq).trans (h g))
  refine ⟨P,?_,?_⟩
  · unfold P
    rw [card_image_of_injective _ inj]
    rw [SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card, Set.toFinite_toFinset]
  intro π
  obtain ⟨H,eq,sub,_⟩ := overlay_preserves π P
  apply Set.Subset.antisymm
  · rw [← eq]
    exact SimpleGraph.edgeSet_mono sub
  intro e he
  have mem : f e ∈ P := mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr he)
  have adj : G.Adj (f e).1 (f e).2 := G.mem_edgeSet.mp (by rwa [h])
  rw [← h e]
  exact direct_overlay π P _ _ mem adj

/-- Lines 437–441. For every k ≥ 4, the literal degree test succeeds on
K_(k+2) although even the entire demand set has fewer than k² pairs. -/
theorem literal_batch_fails (k : ℕ) (hk : 4 ≤ k) :
    let V := Fin (k+2)
    let G : SimpleGraph V := ⊤
    ∃ (π : Scheme G) (P : Finset (V × V)),
      Consistent π ∧ overlay π P = G.edgeSet ∧
      k*Fintype.card V < 2*(overlay π P).ncard ∧
      P.card < k^2 ∧ ¬ ∃ Q ⊆ P, Q.card = k^2 := by
  let V := Fin (k+2)
  let G : SimpleGraph V := ⊤
  obtain ⟨π,hπ,_⟩ := Ties.consistent_scheme G (fun _ _ => SimpleGraph.reachable_top) le_rfl
  obtain ⟨P,sz,all⟩ := edge_demands G
  have size : G.edgeSet.ncard = (k+2)*(k+1)/2 := by
    have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
    rw [Set.ncard_eq_toFinset_card,Set.toFinite_toFinset]
    simpa only [G,V,SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card,Set.toFinite_toFinset,Fintype.card_fin,Nat.choose_two_right,show k+2-1=k+1 by omega] using h
  have low : k*Fintype.card V < 2*G.edgeSet.ncard := by
    rw [size,show Fintype.card V = k+2 from Fintype.card_fin _]
    have : k*(k+2)+2 ≤ (k+2)*(k+1) := by nlinarith
    omega
  have few : P.card < k^2 := by
    rw [sz,size]
    have : (k+2)*(k+1) < 2*k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
    omega
  refine ⟨π,P,hπ,all π,by rw [all π];exact low,few,?_⟩
  rintro ⟨Q,sub,eq⟩
  exact not_lt_of_ge ((eq.ge).trans (card_le_card sub)) few
end Better
