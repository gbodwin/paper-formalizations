import WeightedAdditive.Ends
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V] {P : Finset (V × V)} {k L : ℕ}

omit [Fintype V] in
theorem constrained (G : Graph V) (F : Ed V) (P : Finset (V × V)) (L : ℕ) :
    ∃ B ⊆ G.E, #B ≤ #P*L ∧ ∀ p ∈ P, ∀ c, Feasible G F p.1 p.2 L c →
      Can G (F ∪ B) p.1 p.2 c := by
  let C := fun (p : V × V) B => ∀ c, Feasible G F p.1 p.2 L c → Can G (F ∪ B) p.1 p.2 c
  refine batch (C := C) (fun _ _ _ h w c f => (w c f).mono (union_subset_union Subset.rfl h)) ?_
  intro p _
  by_cases h : ∃ c, Feasible G F p.1 p.2 L c
  · obtain ⟨a,⟨_,hk,_,_,q⟩,ha⟩ := minimum h
    refine ⟨_,sdiff_subset.trans q.sub,q.cost.trans hk,fun c f => (q.use ?_).weaken (ha _ f)⟩
    intro e he
    by_cases h : e ∈ F
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  exact ⟨∅,empty_subset _,by simp,fun c f => (h ⟨c,f⟩).elim⟩

def Ready (G : Graph V) (F : Ed V) (L : ℕ) (p : V × V) :=
  Feasible G F p.1 p.2 L (dist G p.1 p.2)

def OK (G : Graph V) (H : Ed V) (c : ℝ) (p : V × V) :=
  Reach G p.1 p.2 → Can G H p.1 p.2 (dist G p.1 p.2 + c)

omit [Fintype V] in
theorem OK.mono {p : V × V} (h : OK G F a p) (sub : F ⊆ H) (le : a ≤ b) :
    OK G H b p := fun hr => (Can.mono (h hr) sub).weaken (by linarith)

theorem longPhase (hl : Light G F d) (P : Finset (V × V))
    (hn : 0 < Fintype.card V) (hk : 0 < k) (big : Fintype.card V ≤ k*((L+1)*d)) :
    ∃ B ⊆ G.E, #B ≤ 1536*k*Fintype.card V ∧ ∃ T : Finset (V × V), 512*#T ≤ #P ∧
      ∀ p ∈ P, p ∉ T → Ready G F L p ∨ OK G B (2*G.W) p := by
  have aux : ∀ p : V × V, ∃ N : Finset V, Fintype.card V ≤ 3*k*#N ∧
      (Ready G F L p ∨ ∀ r ∈ N, ∀ B, (∀ x, Reach G x r → Can G B x r (dist G x r)) → OK G B (2*G.W) p) := by
    rintro ⟨x,y⟩
    by_cases hc : Reach G x y
    swap
    · exact ⟨univ,by rw [card_univ]; exact Nat.le_mul_of_pos_left _ (by omega),
        .inr (fun _ _ _ _ hr => (hc hr).elim)⟩
    obtain ⟨i,A,Z,q⟩ := geodesic F hc
    by_cases h : i ≤ L
    · exact ⟨univ,by rw [card_univ]; exact Nat.le_mul_of_pos_left _ (by omega),
        .inl ⟨_,h,_,_,q⟩⟩
    have count := theorem5 hl q (tight_dist G x y)
    refine ⟨around F Z,?_,.inr ?_⟩
    · have hle := (Nat.mul_le_mul_right d (by omega : L+1 ≤ i)).trans count
      exact big.trans ((Nat.mul_le_mul_left k hle).trans (by apply le_of_eq; ring))
    intro r hr B hb _
    obtain ⟨v,hv,e⟩ := mem_around.mp hr
    exact viaTree hb q hv (hl.1 e)
  choose N size good using aux
  obtain ⟨R,T,_,sz,st,hits⟩ := sample N P (3*k) (fun p _ => size p) hn
  obtain ⟨B,sub,cb,tr⟩ := trees G R
  refine ⟨B,sub,cb.trans (Nat.mul_le_mul_right _ (by omega)),T,st,?_⟩
  intro p hp ht
  obtain ⟨r,hr,e⟩ := hits p hp ht
  exact (good p).imp_right (fun g => g _ e _ (tr r hr))

def Supply (G : Graph V) (F : Ed V) (L k cost : ℕ) (c : ℝ) :=
  ∀ R : Finset V, #R ≤ 6144*k → ∃ H ⊆ G.E, #H ≤ cost ∧
    ∀ r ∈ R, ∀ s ∈ R, ∀ a, Feasible G F r s L a → Can G (F ∪ H) r s (a+c)

omit [Fintype V] in
theorem supplyFour (G : Graph V) (F : Ed V) (L k : ℕ) : Supply G F L k ((6144*k)^2*L) 0 := by
  intro R hR
  obtain ⟨H,sub,sz,h⟩ := constrained G F (R ×ˢ R) L
  rw [card_product,← sq] at sz
  refine ⟨H,sub,sz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR _)),?_⟩
  intro r hr s hs a ha
  rw [add_zero]
  exact h (r,s) (mem_product.mpr ⟨hr,hs⟩) _ ha

theorem supplyEight (G : Graph V) (F : Ed V) (L : ℕ) {q : ℕ} (hq : 0 < q) :
    Supply G F L (q^2) (560*Fintype.card V*q) (4*G.W) := by
  intro R hR
  have bound : #R ≤ (80*q)^2 := by
    rw [mul_pow]
    exact hR.trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨H,sp,sz⟩ := subset_param G R (by omega : 0 < 80*q) bound
  refine ⟨H,sp.1,sz.trans (by apply le_of_eq; ring),?_⟩
  rintro r hr s hs a ⟨_,_,_,_,p⟩
  have w : Can G H r s (dist G r s + 4*G.W) := sp.2 (r,s) (mem_product.mpr ⟨hr,hs⟩) ⟨_,p.use p.sub⟩
  exact (w.mono subset_union_right).weaken (by linarith [p.lower])

theorem endsPhase (hl : Light G F d) (P : Finset (V × V))
    (hn : 0 < Fintype.card V) (hk : 0 < k) (big : Fintype.card V ≤ k*((j+1)*d))
    (sup : Supply G F L k i c) (hc : 0 ≤ c) :
    ∃ H ⊆ G.E, #H ≤ #F + #P*(2*j) + i ∧ ∃ T : Finset (V × V), 256*#T ≤ #P ∧
      ∀ p ∈ P, p ∉ T → Ready G F L p → OK G H (4*G.W + c) p := by
  choose B sub sz N M pl using fun p : V × V => plan hl p.1 p.2 L hk big
  obtain ⟨R,T,_,cr,ct,hit⟩ := sample N P (6*k) (fun p _ => (pl p).1.1) hn
  obtain ⟨S,U,_,cs,cu,hit'⟩ := sample M P (6*k) (fun p _ => (pl p).1.2) hn
  obtain ⟨A,sa,ca,buy⟩ := sup (R ∪ S) (by have := card_union_le R S; omega)
  let D := P.biUnion B
  have sd : D ⊆ G.E := biUnion_subset.mpr (fun p _ => sub p)
  have cd : #D ≤ #P*(2*j) := card_biUnion_le.trans
    (by simpa using sum_le_card_nsmul P (fun p => #(B p)) (2*j) (fun p _ => sz p))
  let H := F ∪ D ∪ A
  refine ⟨H,union_subset (union_subset hl.1 sd) sa,?_,T ∪ U,?_,?_⟩
  · exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left cd _)) ca)
  · have := card_union_le T U
    omega
  intro p hp htu ready _
  have incl : F ∪ B p ⊆ H := (union_subset_union Subset.rfl (subset_biUnion_of_mem B hp)).trans
    subset_union_left
  rcases (pl p).2 ready with h|h
  · exact (h.mono incl).weaken (by linarith [G.nonneg])
  obtain ⟨r,hr,hN⟩ := hit p hp (fun ht => htu (mem_union_left _ ht))
  obtain ⟨s,hs,hM⟩ := hit' p hp (fun hu => htu (mem_union_right _ hu))
  obtain ⟨_,_,_,l,q,f,le⟩ := h r hN s hM
  have mid := buy r (mem_union_left _ hr) s (mem_union_right _ hs) _ f
  have path := ((l.mono incl).add (mid.mono (union_subset_union subset_union_left Subset.rfl))).add
    (q.mono incl).rev
  exact path.weaken (by linarith)

end WA
