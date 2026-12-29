import PathDiscrepancy.WitnessLayers

/-! Simultaneous original and retained graphs for Lemma 6.10. The finite
vertex sets are explicit. Each site outside a support has no incident edges. -/
namespace PathDiscrepancy.Grid
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {S : Finset Node}
variable {K : Finset (Site C)} {loc : Node → Site C}
variable {I : Type*} {P : Finset I} {paths : I → List Node}

theorem pad_sites (K : Finset (Site C)) (x : C) (N : ℕ) (bound : K.card ≤ N) :
    ∃ T : Finset (Site C), K ⊆ T ∧ T.card = N ∧ ∀ u ∈ T, u ∈ K ∨ u.1 = x := by
  let f : ℕ → Site C := fun i => (x,i)
  have inj : Function.Injective f := fun i j e =>
    Nat.cast_injective (show (i:R) = (j:R) from congrArg (@Prod.snd C R) e)
  have le : N ≤ (K ∪ (range N).image f).card := by
    apply le_trans _ (card_le_card subset_union_right)
    rw [card_image_of_injective _ inj,card_range]
  obtain ⟨T,sub,h,card⟩ := exists_subsuperset_card_eq subset_union_left bound le
  refine ⟨T,sub,card,?_⟩
  intro u hu
  rcases mem_union.mp (h hu) with m|m
  · exact .inl m
  obtain ⟨_,_,rfl⟩ := mem_image.mp m
  exact .inr rfl

theorem placed.columns (draw : placed ψ S loc) {p : List Node} (sub : p.toFinset ⊆ S)
    {x : Node} (hx : x ∈ S) :
    loc x ∈ (p.map loc).toFinset ↔ x ∈ p.toFinset := by
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨y,hy,e⟩
    exact (draw.inj (sub (List.mem_toFinset.mpr hy)) hx e) ▸ hy
  exact fun m => ⟨x,m,rfl⟩

theorem paired (draw : placed ψ S loc) (sub : S.image loc ⊆ K)
    (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i)) :
    ∃ (W : R) (Q : I → List (Site C)), 0 < W ∧
    ∀ i ∈ P, ∃ s t,
      uniqueSimple (compressed E ψ (S.image loc)) (tariff W) s t ((paths i).map loc) ∧
      uniqueSimple (compressed E ψ K) (tariff W) s t (Q i) ∧
      retain (S.image loc) (Q i) = (paths i).map loc ∧ (Q i).toFinset ⊆ K := by
  classical
  have source : ∀ i ∈ P, ∃ b s t, s ∈ S.image loc ∧
      route (sourceStep (S.image loc) E ψ b) s t ((paths i).map loc) := by
    intro i hi
    obtain ⟨b,s,t,h⟩ := rows i hi
    have hs : s ∈ paths i := by
      obtain ⟨p,e⟩ := List.head?_eq_some_iff.mp h.1
      rw [e]
      simp
    refine ⟨b,loc s,loc t,mem_image_of_mem _ (inside _ hi (List.mem_toFinset.mpr hs)),?_,?_,?_⟩
    · rw [List.head?_map,h.1]; rfl
    · rw [List.getLast?_map,h.2.1]; rfl
    exact (List.isChain_map _).mpr (h.2.2.imp (fun {_ _} e => draw.step e))

  obtain ⟨W,pos,high⟩ := above_all P (fun i => cost energy ((paths i).map loc))
  have each : ∀ i ∈ P, ∃ (q : List (Site C)) (s t : Site C),
      uniqueSimple (compressed E ψ (S.image loc)) (tariff W) s t ((paths i).map loc) ∧
      uniqueSimple (compressed E ψ K) (tariff W) s t q ∧
      retain (S.image loc) q = (paths i).map loc ∧ q.toFinset ⊆ K := by
    intro i hi
    obtain ⟨b,s,t,hs,src⟩ := source _ hi
    obtain ⟨q,hq,fq,bound,_⟩ := compressed_unique draw.integral sub hs src pos (high i hi)
    obtain ⟨p,hp,fp,hp',_⟩ := compressed_unique draw.integral (Subset.refl _) hs src pos (high i hi)
    have e : retain (S.image loc) p = p :=
      List.filter_eq_self.mpr (fun _ m => decide_eq_true (hp' (List.mem_toFinset.mpr m)))
    rw [e] at fp
    exact ⟨q,s,t,fp ▸ hp,hq,fq,bound⟩
  choose! Q spec using each
  exact ⟨W,Q,pos,spec⟩

end PathDiscrepancy.Grid
