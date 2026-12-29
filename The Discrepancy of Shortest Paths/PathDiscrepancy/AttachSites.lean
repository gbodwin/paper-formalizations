import PathDiscrepancy.Slices

namespace PathDiscrepancy.Grid
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {S : Finset Node}
variable {K : Finset (Site C)} {loc : Node → Site C}
variable {I : Type*} {P : Finset I} {paths : I → List Node}

theorem placed.embed (draw : placed ψ S loc) (sub : S.image loc ⊆ K) (pos : S.Nonempty) :
    ∃ f : Node → K, (∀ x ∈ S, (f x).val = loc x) ∧ Set.InjOn f S ∧
      ∀ x ∈ S, ∀ y ∈ S, x.1 < y.1 → index K (f x) < index K (f y) := by
  classical
  obtain ⟨v,hv⟩ := pos
  let f := fun x : Node => if hx : x ∈ S then (⟨loc x,sub (mem_image_of_mem loc hx)⟩ : K)
    else ⟨loc v,sub (mem_image_of_mem loc hv)⟩
  have pl : ∀ x ∈ S, (f x).val = loc x := fun x hx => by simp [f,hx]
  refine ⟨f,pl,fun x hx y hy eq => draw.inj hx hy ((pl x hx).symm.trans
    ((congrArg Subtype.val eq).trans (pl y hy))),?_⟩
  intro x hx y hy lt
  unfold index
  rw [pl x hx,pl y hy]
  apply rank_strict (loc x).1.property
  have a : (loc x).1.val = (x.1:R) := congrArg (@Prod.fst R R) (draw x hx)
  have b : (loc y).1.val = (y.1:R) := congrArg (@Prod.fst R R) (draw y hy)
  rw [a,b]
  exact Nat.cast_lt.mpr lt

theorem through (draw : placed ψ S loc) (sub : S.image loc ⊆ K)
    (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i)) :
    ∃ W : R, 0 < W ∧ ∀ i ∈ P, ∃ q : List K,
      Geodesic (baseAdj (links E ψ K) (index K)) (fun u v => tariff W u.val v.val) q ∧
      q.Pairwise (fun x y => index K x < index K y) ∧
      ∀ z ∈ S, loc z ∈ q.map Subtype.val ↔ z ∈ (paths i).toFinset := by
  classical
  obtain ⟨W,pos,high⟩ := above_all P (fun i => cost energy ((paths i).map loc))
  refine ⟨W,pos,?_⟩
  intro i hi
  obtain ⟨b,s,t,h⟩ := rows i hi
  have hs : s ∈ paths i := by
    obtain ⟨p,e⟩ := List.head?_eq_some_iff.mp h.1
    rw [e]
    simp
  have src : route (sourceStep (S.image loc) E ψ b) (loc s) (loc t) ((paths i).map loc) := by
    refine ⟨?_,?_,(List.isChain_map _).mpr (h.2.2.imp (fun {_ _} e => draw.step e))⟩
    · rw [List.head?_map,h.1]; rfl
    rw [List.getLast?_map,h.2.1]; rfl
  obtain ⟨p,uniq,ret,small,rise⟩ := compressed_unique draw.integral sub
    (mem_image_of_mem _ (inside _ hi (List.mem_toFinset.mpr hs))) src pos (high i hi)
  obtain ⟨q,eq⟩ := Domain.represent _ small
  obtain ⟨x,y,chosen⟩ := Domain.included link_iff uniq eq
  have costpos := tariff_positive E ψ K pos
  refine ⟨q,geodesic (fun u v m => costpos _ _ ((link_iff u v).mp m)) chosen,?_,?_⟩
  · rw [← eq] at rise
    let _ : IsTrans K (fun x y => index K x < index K y) :=
      ⟨fun _ _ _ a b => lt_trans a b⟩
    exact List.isChain_iff_pairwise.mp
      ((List.isChain_map (R := fun x y => level x < level y) Subtype.val).mp rise)
  intro z hz
  rw [eq,← draw.columns (inside i hi) hz,← ret,retain_toFinset,mem_inter]
  simp [mem_image_of_mem loc hz]

end PathDiscrepancy.Grid
