import WeightedAdditive.Light
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

theorem Path.zero (p : Path G F x y a 0 A Z) : Can G F x y a :=
  ⟨_,le_rfl,_,_,p⟩

theorem exactRoute (hc : Reach G x y) : Can G G.E x y (dist G x y) := by
  obtain ⟨_,_,_,p⟩ := geodesic G.E hc
  exact p.use p.sub

def allowance (G : Graph V) (tag : Bool) : ℝ := if tag then G.W else 2*G.W

theorem roundUp (G : Graph V) {a b : ℝ} (h : b ≤ a) (k : a ≤ b + 2*G.W) :
    ∃ t, a ≤ b + allowance G t ∧ b + allowance G t ≤ a + G.W := by
  by_cases hh : a ≤ b + G.W
  · exact ⟨true,hh,by change b + G.W ≤ _; linarith⟩
  exact ⟨false,k,by change b + 2*G.W ≤ _; linarith⟩

variable [Fintype V] {S : Finset V}

def marks (G : Graph V) (S : Finset V) (F : Ed V) : Finset (V × V × Bool) :=
  (S ×ˢ (univ ×ˢ univ)).filter fun p =>
    Can G F p.1 p.2.1 (dist G p.1 p.2.1 + allowance G p.2.2)

theorem marks_mono (G : Graph V) (S : Finset V) (h : F ⊆ H) :
    marks G S F ⊆ marks G S H := by
  intro p hp
  obtain ⟨hu,hc⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hu,hc.mono h⟩

theorem mark (hs : x ∈ S) (sub : F ⊆ G.E) (p : Can G F x z a)
    (h : a ≤ dist G x z + 2*G.W) :
    ∃ t, (x,z,t) ∈ marks G S F ∧ dist G x z + allowance G t ≤ a + G.W := by
  obtain ⟨t,ht,le⟩ := roundUp G (p.mono sub).lower h
  exact ⟨t,mem_filter.mpr ⟨by simp [hs],p.weaken ht⟩,le⟩

theorem charge (hx : x ∈ S) (hy : y ∈ S) (sub : F ⊆ G.E)
    (p : Path G F x y (dist G x y) i A Z)
    (bad : ¬ Can G F x y (dist G x y + 4*G.W)) :
    #(around F Z) ≤ #(marks G S (F ∪ A) \ marks G S F) := by
  refine card_le_card_of_surjOn (fun t : V × V × Bool => t.2.1) ?_
  intro r hr
  obtain ⟨v,hv,e⟩ := mem_around.mp hr
  obtain ⟨b,c,_,_,_,_,_,_,l,q,eq,_,ha,_⟩ := p.cut hv
  have edge := Can.edge (sub e) e
  have eg := edge.mono sub
  have hl : b ≤ dist G x r + G.w s(v,r) := by
    have h := (((exactRoute (G := G) ⟨_,(l.use l.sub).add eg⟩).add eg.rev).add (q.use q.sub)).lower
    linarith
  have hq : c ≤ dist G y r + G.w s(v,r) := by
    have h := (((l.use l.sub).add eg).add (exactRoute (G := G) ⟨_,(q.rev.use q.sub).add eg⟩).rev).lower
    linarith
  have new := edge.mono (subset_union_left (s₂ := A))
  have bound := G.bound _ (sub e)
  have sub' := union_subset sub p.sub
  obtain ⟨t,mt,ht⟩ := mark hx sub'
    ((l.use (by rw [ha]; exact subset_union_left.trans subset_union_right)).add new)
    (by linarith)
  obtain ⟨u,mu,hu⟩ := mark hy sub'
    ((q.rev.use (by rw [ha]; exact subset_union_right.trans subset_union_right)).add new)
    (by linarith)
  by_cases old : (x,r,t) ∈ marks G S F
  · refine ⟨(y,r,u),mem_sdiff.mpr ⟨mu,?_⟩,rfl⟩
    intro old'
    apply bad
    have a' : Can G F x r (dist G x r + allowance G t) := (mem_filter.mp old).2
    have b' : Can G F y r (dist G y r + allowance G u) := (mem_filter.mp old').2
    exact (a'.add b'.rev).weaken (by linarith)
  exact ⟨(x,r,t),mem_sdiff.mpr ⟨mt,old⟩,rfl⟩

omit [Fintype V] in
theorem union_cost (F A : Ed V) : #(F ∪ A) = #F + #(A \ F) := by
  have h := card_sdiff_add_card_eq_card (subset_union_left (s₁ := F) (s₂ := A))
  rw [union_sdiff_left] at h
  omega

theorem buy {F : Ed V} (S : Finset V) (hl : Light G F d) (hd : 0 < d) :
    ∃ H, Spans G H (S ×ˢ S) (4*G.W) ∧
      #H*d + 3*#(marks G S F) ≤ #F*d + 3*#(marks G S H) := by
  by_cases h : Spans G F (S ×ˢ S) (4*G.W)
  · exact ⟨F,h,le_rfl⟩
  have h' := mt (fun t => And.intro hl.1 t : (∀ p ∈ S ×ˢ S,
    Reach G p.1 p.2 → Can G F p.1 p.2 (dist G p.1 p.2 + 4*G.W)) → Spans G F (S ×ˢ S) (4*G.W)) h
  obtain ⟨⟨x,y⟩,hxy,failure⟩ := not_forall₂.mp h'
  obtain ⟨reach,bad⟩ := not_imp.mp failure
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨i,A,Z,p⟩ := geodesic F (x := x) (y := y) (G := G) reach
  have ne : ¬ A ⊆ F := fun sub =>
    bad ((p.use sub).weaken (by dsimp; linarith [G.nonneg]))
  have strict : #F < #(F ∪ A) := card_lt_card ⟨subset_union_left,fun hh =>
    ne (subset_union_right.trans hh)⟩
  have next : Light G (F ∪ A) d := by
    refine ⟨union_subset hl.1 p.sub,fun u v e en => ?_⟩
    obtain ⟨R,hr,hR⟩ := hl.2 u v e (fun he => en (mem_union_left _ he))
    exact ⟨R,hr,fun r hm => ⟨mem_union_left _ (hR r hm).1,(hR r hm).2⟩⟩
  obtain ⟨H,good,hH⟩ := buy S next hd
  have count := (Nat.mul_le_mul_right d p.cost).trans ((theorem5 hl p (tight_dist G x y)).trans
    (Nat.mul_le_mul_left 3 (charge hx hy hl.1 p bad)))
  have hmarks := card_sdiff_add_card_eq_card
    (marks_mono G S (subset_union_left (s₁ := F) (s₂ := A)))
  rw [union_cost,add_mul] at hH
  exact ⟨H,good,by omega⟩
termination_by #G.E - #F
decreasing_by
  have hle := card_le_card next.1
  omega

theorem subset_param (G : Graph V) (S : Finset V) (hd : 0 < d) (hs : #S ≤ d^2) :
    ∃ H, Spans G H (S ×ˢ S) (4*G.W) ∧ #H ≤ 7 * Fintype.card V * d := by
  obtain ⟨F,hl,sz⟩ := init G d
  obtain ⟨H,sp,h⟩ := buy S hl hd
  have count : #(marks G S H) ≤ d^2 * (Fintype.card V * 2) := by
    apply (card_le_card (filter_subset ..)).trans
    simpa using Nat.mul_le_mul_right (Fintype.card V * 2) hs
  refine ⟨H,sp,Nat.le_of_mul_le_mul_right ?_ hd⟩
  calc
    #H * d ≤ (Fintype.card V * d)*d + 3*(d^2 * (Fintype.card V * 2)) := by
      have := Nat.mul_le_mul_right d sz
      omega
    _ = _ := by ring

end WA
