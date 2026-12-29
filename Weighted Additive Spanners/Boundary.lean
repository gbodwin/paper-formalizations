import Adjacency

/-! Refine WA.twoWay from WeightedAdditive.Majority with the exact edge set. -/
open Finset
open scoped Classical
noncomputable section
namespace WA.Neighborhood
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

theorem inventory (p : Path G F x y a i A Z) : ∃ u v l, Chain G F x y a i Z u v l ∧
    (range i).image (fun j => s(u j,v j)) = A \ F ∧
    ∀ j < i, Can G G.E (v j) y (a-l j-weights G u v j) := by
  induction p with
  | nil x =>
    exact ⟨fun _ => x,fun _ => x,fun _ => 0,by constructor <;> intros <;> omega,by simp,by intros; omega⟩
  | @step r s t b m D T e q ih =>
    obtain ⟨u,v,l,h,inv,tail⟩ := ih
    let L := fun j => G.w s(r,s) + l j
    have front : ∀ j < m, Can G G.E r (u j) (L j) :=
      fun j hj => (Can.edge e e).add (h.before j hj)
    have back : ∀ j < m, Can G G.E (u j) t (G.w s(r,s) + b - L j) :=
      fun j hj => (h.after j hj).weaken (by unfold L; linarith)
    have last : ∀ j < m, Can G G.E (v j) t (G.w s(r,s)+b-L j-weights G u v j) :=
      fun j hj => (tail j hj).weaken (by unfold L; linarith)
    have nonneg : ∀ j < m, 0 ≤ L j :=
      fun j hj => add_nonneg (G.pos _ e).le (h.nn j hj)
    have diff : ∀ j, j+1 < m → L j + weights G u v j ≤ L (j+1) :=
      fun j hj => by unfold L; linarith [h.gap j hj]
    have edge : ∀ j < m, u j ∈ insert r T ∧ v j ∈ insert r T ∧
        s(u j,v j) ∈ G.E ∧ s(u j,v j) ∉ F := by
      intro j hj
      obtain ⟨hu,hv,he⟩ := h.edges j hj
      exact ⟨mem_insert_of_mem hu,mem_insert_of_mem hv,he⟩
    by_cases he : s(r,s) ∈ F
    · simp only [miss,he,↓reduceIte,zero_add]
      exact ⟨u,v,L,⟨edge,front,back,nonneg,diff⟩,by rw [insert_sdiff_of_mem _ he,inv],last⟩
    simp only [miss,he,↓reduceIte,Nat.one_add]
    refine ⟨prepend r u,prepend s v,prepend 0 L,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · rintro (_|j) hj
      · exact ⟨mem_insert_self ..,mem_insert_of_mem q.ends.1,e,he⟩
      exact edge j (by omega)
    · rintro (_|j) hj
      · exact Can.refl ..
      exact front j (by omega)
    · rintro (_|j) hj
      · exact ((Can.edge e e).add (q.use q.sub)).weaken (by simp [prepend])
      exact back j (by omega)
    · rintro (_|j) hj
      · exact le_rfl
      exact nonneg j (by omega)
    · rintro (_|j) hj
      · change 0 + G.w s(r,s) ≤ G.w s(r,s) + l 0
        linarith [h.nn 0 (by omega)]
      exact diff j (by omega)
    · rw [insert_sdiff_of_notMem _ he,← inv]
      ext f
      simp only [mem_image,mem_range,mem_insert]
      constructor
      · rintro ⟨j,hj,eq⟩
        cases j with
        | zero => exact .inl eq.symm
        | succ j => exact .inr ⟨j,by omega,eq⟩
      · rintro (rfl|⟨j,hj,rfl⟩)
        · exact ⟨0,by omega,rfl⟩
        exact ⟨j+1,by omega,rfl⟩
    · rintro (_|j) hj
      · exact (q.use q.sub).weaken (by simp [prepend,weights])
      exact last j (by omega)

theorem equationOne (sub : H ⊆ G.E) (h : near G H x z) :
    ∃ r, s(z,r) ∈ H ∧ Can G H x r (dist G x r) ∧
      Can G H x z (dist G x r + G.W) := by
  obtain ⟨r,e,p⟩ := h
  exact ⟨r,e,p,(p.add (Can.edge (sub e) e).rev).weaken
    (add_le_add_right (G.bound _ (sub e)) _)⟩

variable [Fintype V]

theorem exactRepair {S : V → Finset V} (pick : Picks G d S) (hd : 0 < d) (hi : 0 < i)
    (p : Path G (selected S) x y a i A Z) (tight : Tight G x y a) :
    ∃ u v l, Chain G (selected S) x y a i Z u v l ∧
      (range i).image (fun j => s(u j,v j)) = A \ selected S ∧
      #(A \ selected S) = i ∧
      (Counts G S u v i d Z ∨ Counts G S (v ∘ flipAt i) (u ∘ flipAt i) i d Z) := by
  obtain ⟨u,v,l,h,inv,back⟩ := inventory p
  refine ⟨u,v,l,h,inv,p.exactCost tight,?_⟩
  rcases lemma3 (weights G u v) hi with m₁|m₂
  · exact .inl (count pick hd h tight m₁)
  exact .inr (count pick hd (h.backwards back) (fun _ e => tight _ e.rev)
    (m₂.trans_le (Nat.mul_le_mul_left _ (postFlip u v G i))))

theorem retained (h : ArbitraryInit G H d) (e : s(x,y) ∈ G.E) (ne : s(x,y) ∉ H) :
    d ≤ #(nbr H x) := by
  obtain ⟨S,law,rfl⟩ := h
  have hn : y ∉ S x := fun hy => ne (chosen.mpr (.inl hy))
  have sz := (law _).2.2 _ (mem_nbr.mpr e) hn
  exact sz.ge.trans (card_le_card fun z hz => mem_nbr.mpr (chosen.mpr (.inl hz)))

open Node
/-- The tail keeps its unit edge. A hub it skipped keeps the spoke. -/
theorem otherSide :
    ∃ (S : Node 1 1 2 → Finset (Node 1 1 2)) (u v z : Node 1 1 2),
      Picks (graph 1 1 2) 2 S ∧ s(u,v) ∈ (graph 1 1 2).E ∧
      s(u,v) ∉ selected S ∧ (graph 1 1 2).w s(u,v) = dist (graph 1 1 2) u v ∧
      u ∈ S z ∧ z ∉ S u ∧ s(u,z) ∈ selected S := by
  choose S sub small opt using fun t : Node 1 1 2 =>
    cheapest (fun w => (graph 1 1 2).w s(t,w)) (nbr (graph 1 1 2).E t) 2
  have h : Picks (graph 1 1 2) 2 S := fun t => ⟨sub t,small t,opt t⟩
  let r : Node 1 1 2 := point 1 0
  let t : Node 1 1 2 := point 0 1
  have ne : (0 : Fin 2) ≠ 1 := by decide
  have e : s(r,t) ∈ (graph 1 1 2).E := by rw [Sym2.eq_swap]; exact bridge_edge 0
  have missrt : s(r,t) ∉ selected S := by
    rw [chosen]
    exact not_or.mpr ⟨no_cross h ne.symm _ _,no_cross h ne _ _⟩
  have eq : (graph 1 1 2).w s(r,t) = dist (graph 1 1 2) r t := by
    have le := potential label lip (exactRoute ⟨_,Can.edge e e⟩).rev
    apply le_antisymm _ (Can.edge e e).lower
    norm_num [r,t,graph,Sym2.lift_mk,len,label,base,ne.symm] at le ⊢
    linarith
  have nx : ¬spokes 1 ⊆ S r := by
    intro inc
    have q := eq_of_subset_of_card_le inc ((small _).trans (spokes_card _).ge)
    have step : point 1 1 ∈ S r := retain_step h le_rfl 1 0
    rw [← q] at step
    simp [spokes] at step
  obtain ⟨z,hz,no⟩ := not_subset.mp nx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have keeps : r ∈ S (hub 1 j) := by
    rw [retain_spokes h le_rfl]
    exact mem_image_of_mem _ (mem_univ 0)
  exact ⟨S,r,t,hub 1 j,h,e,missrt,eq,keeps,no,chosen.mpr (.inr keeps)⟩

end WA.Neighborhood
