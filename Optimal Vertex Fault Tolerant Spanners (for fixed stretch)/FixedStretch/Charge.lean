import FixedStretch.Marks

namespace FixedStretch
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem Clear.sub {S : Set (List V)} {l w : List V}
    (hc : Clear S w) (h : l <:+: w) : Clear S l := by
  intro t ht
  exact ⟨fun g => (hc t ht).1 (g.trans h),fun g => (hc t ht).2 (g.trans h)⟩

variable (G) (S : Set (List V))

def Cap (r C f : ℕ) := ∀ j, 1 ≤ j → j < r → ∀ x : V × V,
  (routes G S j x).card ≤ C*f^(j-1)

theorem route_tail (t C f M : ℕ) (hu : ∀ x, G.degree x ≤ M)
    (hc : Cap G S (t+2) C f) (a b : V) :
    (routes G S (t+2) (a,b)).card ≤ M*(C*f^t) := by
  let A := {l | Clear S l}
  have hs : (routes G S (t+2) (a,b)).card ≤ fiber G (after A) (t+2) a b := by
    apply card_le_card
    intro p hp
    obtain ⟨hl,hp⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨hl,hp.sub ?_⟩
    exact ⟨[a],[],by simp [p.cons_tail_support]⟩
  apply hs.trans
  rw [fiber_succ]
  apply (sum_le_card_nsmul _ _ (C*f^t) (fun x _ => hc (t+1) (by omega) (by omega) (x,b))).trans
  rw [smul_eq_mul,card_neighborFinset_eq_degree]
  exact Nat.mul_le_mul_right _ (hu a)

noncomputable def via (i : ℕ) (a b x : V) :=
  (routes G S i (a,b)).filter fun p => x ∈ p.support ∧ x ≠ a ∧ x ≠ b

theorem route_via (t C f : ℕ) (hc : Cap G S (t+2) C f) (a b x : V) :
    (via G S (t+2) a b x).card ≤ (t+1)*(C^2*f^t) := by
  let T (j : ℕ) := ((routes G S j (a,x)) ×ˢ
    (routes G S (t+2-j) (x,b))).image (fun pq => pq.1.append pq.2)
  have hs : via G S (t+2) a b x ⊆ (Ico 1 (t+2)).biUnion T := by
    intro p hp
    obtain ⟨hm,hx,ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hl,hp⟩ := mem_filter.mp hm
    have hl' := mem_finsetWalkLength_iff.mp hl
    let l := p.takeUntil x hx
    let r := p.dropUntil x hx
    have he : l.length + r.length = t+2 := by rw [← Walk.length_append,p.take_spec,hl']
    have h1 : l.length ≠ 0 := fun h => ha (Walk.eq_of_length_eq_zero h).symm
    have h2 : r.length ≠ 0 := fun h => hb (Walk.eq_of_length_eq_zero h)
    refine mem_biUnion.mpr ⟨l.length,mem_Ico.mpr ⟨by omega,by omega⟩,
      mem_image.mpr ⟨(l,r),mem_product.mpr ⟨?_,?_⟩,p.take_spec hx⟩⟩
    · exact mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr rfl,
        hp.sub (Walk.isSubwalk_iff_support_isInfix.mp (p.isSubwalk_takeUntil hx))⟩
    · exact mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr (show r.length = _ by omega),
        hp.sub (Walk.isSubwalk_iff_support_isInfix.mp (p.isSubwalk_dropUntil hx))⟩
  apply (card_le_card hs).trans
  have ht : (Ico 1 (t+2)).card = t+1 := by rw [Nat.card_Ico]; omega
  rw [← ht]
  apply card_biUnion_le_card_mul
  intro j hj
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  apply card_image_le.trans
  rw [card_product]
  apply (Nat.mul_le_mul (hc j h1 h2 (a,x)) (hc (t+2-j) (by omega) (by omega) (x,b))).trans
  rw [mul_mul_mul_comm,← pow_add,show j-1+(t+2-j-1)=t by omega,sq]

omit [Fintype V] in
private theorem cross {B : Finset (V × Sym2 V)} {g : ℕ}
    (hB : IsBlockingSet G g (B : Set (V × Sym2 V))) {a b : V}
    (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (hne : p ≠ q) (hl : p.length + q.length ≤ g) :
    ∃ z ∈ B, (z.2 ∈ p.edges ∨ z.2 ∈ q.edges) ∧
      (z.1 ∈ p.support ∨ z.1 ∈ q.support) := by
  let E := p.edges.toFinset ∪ q.edges.toFinset
  let H := edgeGraph E
  have mem : ∀ d ∈ E, d ∈ p.edges ∨ d ∈ q.edges := by simp [E]
  have hh : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    intro d hd
    exact (mem d ((mem_edgeGraph _ _).mp hd).1).elim
      (fun h => p.edges_subset_edgeSet h) (fun h => q.edges_subset_edgeSet h)
  have pl : ∀ d ∈ p.edges, d ∈ H.edgeSet := fun d hd =>
    (mem_edgeGraph _ _).mpr ⟨by simp [E,hd],G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet hd)⟩
  have ql : ∀ d ∈ q.edges, d ∈ H.edgeSet := fun d hd =>
    (mem_edgeGraph _ _).mpr ⟨by simp [E,hd],G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet hd)⟩
  have hne' : p.transfer H pl ≠ q.transfer H ql := by
    intro he
    exact hne (Walk.support_injective (by simpa using congrArg Walk.support he))
  obtain ⟨u,hu,_,c,hc,hcl⟩ :=
    (hp.transfer pl).exists_isCycle_length_le_add_of_ne (hq.transfer ql) hne'
  obtain ⟨x,e,hz,hx,he⟩ := hB.2 (c.mapLe hh) (hc.mapLe hh) (by
    simp only [Walk.length_transfer] at hcl
    rw [Walk.length_mapLe]; exact hcl.trans hl)
  have edge : ∀ d ∈ c.edges, d ∈ p.edges ∨ d ∈ q.edges := fun d hd =>
    mem d ((mem_edgeGraph _ _).mp (c.edges_subset_edgeSet hd)).1
  refine ⟨(x,e),hz,edge e (by simpa using he),?_⟩
  change x ∈ p.support ∨ x ∈ q.support
  have hx' : x ∈ c.support := by simpa using hx
  rcases Walk.mem_support_iff_exists_mem_edges.mp hx' with rfl | ⟨d,hd,hxd⟩
  · exact .inl (by simpa using hu)
  rcases edge d hd with h|h
  · exact .inl (Walk.mem_support_iff_exists_mem_edges.mpr (.inr ⟨d,h,hxd⟩))
  · exact .inr (Walk.mem_support_iff_exists_mem_edges.mpr (.inr ⟨d,h,hxd⟩))

noncomputable def matchingWalks (S' : Set (List V)) (i : ℕ) (a b : V) :=
  (G.finsetWalkLength i a b).filter fun p => p.support ∈ S'

noncomputable def charged (B : Finset (V × Sym2 V)) (i : ℕ) (a b : V) :=
  (matchingWalks G (bad (marks (augmented G B))) i a b ×ˢ routes G S i (a,b)) ∪
   B.biUnion (fun z => matchingWalks G (bad (linkWords z.2)) i a b ×ˢ via G S i a b z.1)

omit [Fintype V] [DecidableEq V] in
private theorem edge_bad {a b : V} {p : G.Walk a b} {e : Sym2 V}
    (he : e ∈ p.edges) : p.support ∈ bad (linkWords e) := by
  intro h
  induction e with | _ u v =>
    have ht := h [u,v] ⟨u,v,rfl,rfl⟩
    exact (Walk.infix_support_iff_mem_edges.mpr he).elim ht.1 ht.2

theorem charge_cover {B : Finset (V × Sym2 V)} {i g : ℕ}
    (hB : IsBlockingSet G g (B : Set (V × Sym2 V))) (hg : 2*i ≤ g)
    (a b : V) (p q : G.Walk a b)
    (hp : p ∈ routes G S i (a,b)) (hq : q ∈ routes G S i (a,b)) (hne : p ≠ q) :
    (p,q) ∈ charged G S B i a b ∨ (q,p) ∈ charged G S B i a b := by
  have pl := (mem_filter.mp hp).1
  have ql := (mem_filter.mp hq).1
  by_cases cp : Clear (marks (augmented G B)) p.support
  case neg => exact Or.inl (mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨pl,cp⟩,hq⟩))
  by_cases cq : Clear (marks (augmented G B)) q.support
  case neg => exact Or.inr (mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨ql,cq⟩,hp⟩))
  obtain ⟨⟨x,e⟩,hz,he,hx⟩ := cross G hB p q (mark_path G B p cp) (mark_path G B q cq)
    hne (by rw [mem_finsetWalkLength_iff.mp pl,mem_finsetWalkLength_iff.mp ql]; omega)
  have hn := (hB.1 (show (x,e) ∈ (B : Set (V × Sym2 V)) from hz)).2
  rcases he with he|he
  · have h := mark_avoid G B p cp hz hn he
    exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨(x,e),hz,
      mem_product.mpr ⟨mem_filter.mpr ⟨pl,edge_bad G he⟩,mem_filter.mpr
        ⟨hq,hx.resolve_left h,fun heq => h (heq.symm ▸ p.start_mem_support),
          fun heq => h (heq.symm ▸ p.end_mem_support)⟩⟩⟩))
  · have h := mark_avoid G B q cq hz hn he
    exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨(x,e),hz,
      mem_product.mpr ⟨mem_filter.mpr ⟨ql,edge_bad G he⟩,mem_filter.mpr
        ⟨hp,hx.resolve_right h,fun heq => h (heq.symm ▸ q.start_mem_support),
          fun heq => h (heq.symm ▸ q.end_mem_support)⟩⟩⟩))

theorem charge_local {B : Finset (V × Sym2 V)} {i g : ℕ}
    (hB : IsBlockingSet G g (B : Set (V × Sym2 V))) (hg : 2*i ≤ g) (a b : V) :
    (routes G S i (a,b)).card^2 ≤ (routes G S i (a,b)).card +
    2*(charged G S B i a b).card := by
  classical
  let P := routes G S i (a,b)
  let T := charged G S B i a b
  have hs : P ×ˢ P ⊆ (P.image fun p => (p,p)) ∪ (T ∪ T.image Prod.swap) := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    by_cases hn : p = q
    · subst q; exact mem_union_left _ (mem_image_of_mem _ hp)
    apply mem_union_right
    rcases charge_cover G S hB hg a b p q hp hq hn with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image_of_mem Prod.swap h)
  rw [sq,← card_product,two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))

theorem charge_count (B : Finset (V × Sym2 V)) (t C f M : ℕ)
    (hu : ∀ x, G.degree x ≤ M) (hc : Cap G S (t+2) C f) :
    (∑ x : V × V, (charged G S B (t+2) x.1 x.2).card) ≤
      4^(t+1)*(augmented G B).card*M^t * (M*(C*f^t)) +
      B.card * (4*2^(t+1)*M^(t+1) * ((t+1)*(C^2*f^t))) := by
  let L := M*(C*f^t)
  let R := (t+1)*(C^2*f^t)
  let A := bad (marks (augmented G B))
  let E (z : V × Sym2 V) := bad (linkWords z.2)
  have h : ∀ a b, (charged G S B (t+2) a b).card ≤
      fiber G A (t+2) a b * L + ∑ z ∈ B, fiber G (E z) (t+2) a b * R := by
    intro a b
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · rw [card_product]
      exact Nat.mul_le_mul_left _ (route_tail G S t C f M hu hc a b)
    · apply card_biUnion_le.trans
      apply sum_le_sum
      intro z _
      rw [card_product]
      exact Nat.mul_le_mul_left _ (route_via G S t C f hc a b z.1)
  apply (sum_le_sum (s := univ) (fun x _ => h x.1 x.2)).trans
  rw [sum_add_distrib,← sum_mul,sum_comm (t := B)]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right L (marks_bad G M hu t (augmented G B))
  · apply sum_le_card_nsmul
    intro z _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right R (link_bound G M hu (t+1) z.2)

end FixedStretch
