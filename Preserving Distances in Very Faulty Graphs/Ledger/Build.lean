import Ledger.Layout
namespace VeryFaulty.Unit.Identify
open Finset Sum
variable {W I J A B : Type} {d e L g k β : ℕ}

theorem cleanLift [DecidableEq W] (f : A ↪ W) {P : Edges A} (h : Clean P) :
    Clean (lift f P) := by
  intro x y he hr
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨u,hu,eq⟩ := mem_image.mp hr
  exact h hab ((map_inj f.injective (show mapEdge f u = mapEdge f (b,a) from eq)) ▸ hu)

theorem exterior [DecidableEq W] {Z : W → Prop} {K : Edges W}
    (hon : On K Z) (f : Vertex d ↪ W) (meet : ∀ x, Z (f x) → ∃ i, leaf i = x)
    {a b} (h : (a,b) ∈ lift f (tree d)) (r : (b,a) ∈ K) : False := by
  obtain ⟨⟨x,y⟩,m,eq⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨i,rfl⟩ := meet x (hon r).2
  obtain ⟨j,rfl⟩ := meet y (hon r).1
  rw [tree,Comb.mem] at m
  exact notMem_empty _ m.2

theorem simple [DecidableEq W] {X : I → W} {Y : J → W} {K : Edges W}
    {z : I → Fin d} {w : J → Fin e}
    (M : Layout X Y (fun i => leaf (z i)) (fun j => leaf (w j)))
    (hon : On K M.Z) (clean : Clean K) :
    Clean (unionGraph M (tree d) K (tree e)) := by
  have hl (x) (h : M.Z (M.left x)) : ∃ i, leaf i = x := by
    obtain ⟨i,m⟩ := M.meetL x h
    exact ⟨z i,m⟩
  have hr (x) (h : M.Z (M.right x)) : ∃ i, leaf i = x := by
    obtain ⟨i,m⟩ := M.meetR x h
    exact ⟨w i,m⟩
  have cross {a b : W} (l : (a,b) ∈ lift M.left (tree d)) (r : (b,a) ∈ lift M.right (tree e)) : False := by
    obtain ⟨⟨x,y⟩,_,eq⟩ := mem_image.mp l
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨u,_,eq⟩ := mem_image.mp r
    exact M.apart y u.1 (Prod.mk.inj eq).1.symm
  intro a b h q
  simp only [unionGraph,mem_union] at h q
  rcases h with (l|m)|r <;> rcases q with (l'|m')|r'
  · exact cleanLift _ (Comb.clean 0 trivialTree baseGood.simple) l l'
  · exact exterior hon _ hl l m'
  · exact cross l r'
  · exact exterior hon _ hl l' m
  · exact clean m m'
  · exact exterior hon _ hr r' m
  · exact cross l' r
  · exact exterior hon _ hr r m'
  · exact cleanLift _ (Comb.clean 0 trivialTree baseGood.simple) r r'

theorem sites [Fintype I] (hg : 0 < g) (cap : Fintype.card I * g ≤ d) :
    ∃ z : I → Fin d, Spaced z g ∧ Function.Injective (fun i => leaf (z i)) := by
  let f := Fintype.equivFin I
  let z := fun i => (⟨(f i).val * g,lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (f i).isLt hg) cap⟩ : Fin d)
  have h : Spaced z g := by
    intro x y ne
    have : f x ≠ f y := fun h => ne (f.injective h)
    have m1 := (z x).isLt
    have m2 := (z y).isLt
    simp only [z] at m1 m2
    rcases lt_or_gt_of_ne this with m|m
    · have b := Nat.mul_le_mul_right g (show (f x).val+1 ≤ (f y).val from m)
      rw [Nat.succ_mul] at b
      simp only [radius,Comb.gap,z]; omega
    · have b := Nat.mul_le_mul_right g (show (f y).val+1 ≤ (f x).val from m)
      rw [Nat.succ_mul] at b
      simp only [radius,Comb.gap,z]; omega
  refine ⟨z,h,?_⟩
  intro x y e
  by_contra ne
  have a := h x y ne
  have eq : z x = z y := (Prod.mk.inj (inr.inj e)).1
  rw [eq] at a; omega

theorem size (hd : 0 < d) : 2*Fintype.card (Vertex d) = 3*d^2+5*d := by
  have h : 2*Fintype.card (Vertex d) = d*((d+1)*(0+3))+d*(2*Fintype.card (Fin 1)) :=
    Comb.size_next hd 0 trivialTree
  rw [h,Fintype.card_fin]; ring

noncomputable local instance instVertex (n : ℕ) : DecidableEq (Vertex n) := Classical.typeDecidableEq _
/-- Unused copies of identified vertices are isolated. -/
theorem build [Fintype W] [Fintype I] [Fintype J] [DecidableEq W]
    {X : I → W} {Y : J → W} {K : Edges W}
    (hx : Function.Injective X) (hy : Function.Injective Y) (apart : ∀ i j, X i ≠ Y j)
    (h : Inner K X Y L g k) (small : β < g)
    (hd : 0 < d) (he : 0 < e) (cap : Fintype.card I*g ≤ d) (cap' : Fintype.card J*g ≤ e) :
    2*Fintype.card (Space W (Vertex d) (Vertex e)) = 2*Fintype.card W + (3*d^2+5*d) + (3*e^2+5*e) ∧
    ∃ G : Edges (Space W (Vertex d) (Vertex e)), Clean G ∧ ∃ s t : Space W (Vertex d) (Vertex e), s ≠ t ∧
      ∀ H, FT G H one {(s,t)} 2 β → k ≤ (H ∩ lift inl K).card := by
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) small
  obtain ⟨z,hz,hu⟩ := sites hg cap
  obtain ⟨w,hw,hv⟩ := sites hg cap'
  obtain ⟨M,hon⟩ := layout hu hv hx hy apart K
  have inner := embed (Vertex d ⊕ Vertex e) h
  refine ⟨?_,_,simple M hon inner.1,_,_,M.apart (root hd) (root he),?_⟩
  · simp only [Space,Fintype.card_sum]
    rw [← size hd,← size he]; simp only [Vertex,Comb.Node,Fintype.card_sum]; ring
  · exact transfer M hd he hz hw hon inner small
end VeryFaulty.Unit.Identify
