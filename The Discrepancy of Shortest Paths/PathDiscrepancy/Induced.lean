import PathDiscrepancy.PairedGraphs
import PathDiscrepancy.SelectRows

/-! Lemma 6.10. Both path counts refer to sets. The exact size of the
planar vertex support includes the optional isolated vertices. -/
namespace PathDiscrepancy.Grid.Dyadic
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {k : ℕ}

def targetSize (k b : ℕ) := total k * (3*(1048576+1)^3*b^6)

structure Induced (R : Type*) [Field R] [LinearOrder R] (k b : ℕ) where
  h : Input R 1048576 2 (total k)
  P : Finset ℕ
  chosen : selected h P b
  C : Finset R
  loc : Node → Site C
  K : Finset (Site C)
  W : R
  Q : ℕ → List (Site C)
  draw : placed h.ψ (nodes h.L h.m) loc
  base : ((nodes h.L h.m).image loc).card = total k
  sub : (nodes h.L h.m).image loc ⊆ K
  planar : Plane (lattice h.L h.m h.D) h.ψ K
  size : K.card = targetSize k b
  pos : 0 < W
  old_count : (P.image (fun i => (walks h.L h.j h.f i).map loc)).card = total k*b
  new_count : (P.image Q).card = total k*b
  paths : ∀ i ∈ P, ∃ s t,
    uniqueSimple (compressed (lattice h.L h.m h.D) h.ψ ((nodes h.L h.m).image loc))
      (tariff W) s t ((walks h.L h.j h.f i).map loc) ∧
    uniqueSimple (compressed (lattice h.L h.m h.D) h.ψ K) (tariff W) s t (Q i) ∧
    retain ((nodes h.L h.m).image loc) (Q i) = (walks h.L h.j h.f i).map loc ∧
    (Q i).toFinset ⊆ K

theorem induce {b : ℕ} (bp : 1 ≤ b) (h : Input R 1048576 2 (total k))
    {P : Finset ℕ} (sel : selected h P b) : Nonempty (Induced R k b) := by
  obtain ⟨n,deg,l,sub,count,data,rest⟩ := sel
  obtain ⟨C,loc,K,draw,old,keep,_,_,_,bound⟩ := lattice_cuts h.ψ h.L h.m h.D
  rw [n] at bound
  obtain ⟨T,kt,card,_⟩ := pad_sites K (loc (0,0)).1 (targetSize k b)
    (count_rate bound bp deg)
  have planeT : Plane (lattice h.L h.m h.D) h.ψ T := by
    apply plane
    intro e he f hf z hit
    obtain ⟨v,hv,eq⟩ := keep.hits e he f hf z hit
    exact ⟨v,kt hv,eq⟩
  obtain ⟨W,Q,pos,paths⟩ := paired (paths := walks h.L h.j h.f)
    draw (old.trans kt) data.inside (fun i hi => h.routes i (sub hi))
  have oldInj : Set.InjOn (fun i => (walks h.L h.j h.f i).map loc) P := by
    intro i hi j hj eq
    apply data.distinct l hi hj
    ext v
    by_cases hv : v ∈ nodes h.L h.m
    · change v ∈ (walks h.L h.j h.f i).toFinset ↔ v ∈ (walks h.L h.j h.f j).toFinset
      rw [← draw.columns (p := walks h.L h.j h.f i) (data.inside i hi) hv,
        ← draw.columns (p := walks h.L h.j h.f j) (data.inside j hj) hv]
      change (walks h.L h.j h.f i).map loc = (walks h.L h.j h.f j).map loc at eq
      rw [eq]
    exact iff_of_false (fun m => hv (data.inside _ hi m)) (fun m => hv (data.inside _ hj m))
  have newInj : Set.InjOn Q P := by
    intro i hi j hj eq
    obtain ⟨_,_,_,_,a,_⟩ := paths _ hi
    obtain ⟨_,_,_,_,d,_⟩ := paths _ hj
    apply oldInj hi hj
    exact a.symm.trans ((congrArg (retain _) eq).trans d)
  refine ⟨⟨h,P,⟨n,deg,l,sub,count,data,rest⟩,C,loc,T,W,Q,draw,?_,old.trans kt,
    planeT,card,pos,(card_image_of_injOn oldInj).trans count,
    (card_image_of_injOn newInj).trans count,paths⟩⟩
  rw [card_image_of_injOn draw.inj,count_nodes,n]

end PathDiscrepancy.Grid.Dyadic
