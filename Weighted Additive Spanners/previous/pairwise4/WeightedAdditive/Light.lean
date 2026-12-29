import WeightedAdditive.Metric
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V]

def nbr (F : Ed V) (x : V) := univ.filter fun y => s(x,y) ∈ F

def around (F : Ed V) (Z : Finset V) := Z.biUnion (nbr F)

@[simp] theorem mem_nbr : y ∈ nbr F x ↔ s(x,y) ∈ F := by simp [nbr]

@[simp] theorem mem_around : y ∈ around F Z ↔ ∃ v ∈ Z, s(v,y) ∈ F := by simp [around]

def Light (G : Graph V) (F : Ed V) (d : ℕ) :=
  F ⊆ G.E ∧ ∀ x y, s(x,y) ∈ G.E → s(x,y) ∉ F →
    ∃ R : Finset V, #R = d ∧ ∀ r ∈ R, s(x,r) ∈ F ∧ G.w s(x,r) ≤ G.w s(x,y)

omit [Fintype V] in
theorem cheapest (f : V → ℝ) (S : Finset V) (d : ℕ) :
    ∃ R ⊆ S, #R ≤ d ∧ ∀ y ∈ S, y ∉ R → #R = d ∧ ∀ r ∈ R, f r ≤ f y := by
  induction d generalizing S with
  | zero => exact ⟨∅,by simp⟩
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,by simp⟩
    obtain ⟨x,hx,minx⟩ := exists_min_image S f h
    obtain ⟨R,hR,hr,hs⟩ := ih (S.erase x)
    have nx := notMem_mono hR (notMem_erase x S)
    refine ⟨insert x R,insert_subset hx (hR.trans (erase_subset ..)),?_,?_⟩
    · rw [card_insert_of_notMem nx]; omega
    intro y hy hn
    obtain ⟨ne,nr⟩ := not_or.mp (mt mem_insert.mpr hn)
    obtain ⟨eq,le⟩ := hs y (mem_erase.mpr ⟨ne,hy⟩) nr
    rw [card_insert_of_notMem nx,eq]
    refine ⟨rfl,fun r hr => ?_⟩
    rcases mem_insert.mp hr with rfl | hh
    · exact minx y hy
    exact le _ hh

theorem init (G : Graph V) (d : ℕ) :
    ∃ F, Light G F d ∧ #F ≤ Fintype.card V * d := by
  choose R sub small light using fun x => cheapest (fun y => G.w s(x,y)) (nbr G.E x) d
  let F := univ.biUnion fun x => (R x).image fun y => s(x,y)
  have ins : ∀ x y, y ∈ R x → s(x,y) ∈ F :=
    fun x y h => mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ h⟩
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨x,_,h⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_nbr.mp (sub x hy)
  · intro x y e hn
    obtain ⟨eq,l⟩ := light x y (mem_nbr.mpr e) (mt (ins x y) hn)
    exact ⟨R x,eq,fun r hr => ⟨ins x r hr,l r hr⟩⟩
  · apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul univ (fun x => #((R x).image fun y => s(x,y))) d
      (fun x _ => card_image_le.trans (small x))

omit [Fintype V] in
theorem Path.first (p : Path G F x y a i A Z) (h : 0 < i) :
    ∃ u v b c, u ∈ Z ∧ v ∈ Z ∧ s(u,v) ∈ G.E ∧ s(u,v) ∉ F ∧
      Can G F x u b ∧ Can G G.E v y c ∧ a = b + G.w s(u,v) + c ∧ 0 ≤ b ∧ 0 ≤ c := by
  induction p with
  | nil => omega
  | @step u v t a m D T e q ih =>
    by_cases he : s(u,v) ∈ F
    · simp [miss,he] at h
      obtain ⟨r,s,b,c,hr,hs,er,en,l,k,eq,hb,hc⟩ := ih h
      exact ⟨r,s,_,_,mem_insert_of_mem hr,mem_insert_of_mem hs,er,en,
        (Can.edge e he).add l,k,by linarith,add_nonneg (G.pos _ e).le hb,hc⟩
    exact ⟨u,v,_,_,mem_insert_self ..,mem_insert_of_mem q.ends.1,e,he,
      Can.refl ..,q.use q.sub,by simp,le_rfl,q.nn⟩

omit [Fintype V] in
theorem Path.positive (p : Path G F x y a i A Z) (h : 0 < i) : 0 < a := by
  obtain ⟨_,_,_,_,_,_,e,_,_,_,eq,hb,hc⟩ := p.first h
  linarith [G.pos _ e]

theorem block (hl : Light G F d) (p : Path G F x y a i A Z) (hi : 0 < i) :
    ∃ R ⊆ around F Z, #R = d ∧ ∀ r ∈ R, Can G G.E r y a ∧ (2 ≤ i → Can G G.E x r a) := by
  obtain ⟨v,b,c,k,L,M,U,T,l,q,rfl,rfl,rfl,rfl⟩ := p.split hi
  obtain ⟨u,w,e,f,hu,hw,huw,hn,lp,rp,eq,he,hf⟩ := l.first (by decide)
  by_cases h : G.w s(u,w) ≤ c ∨ k = 0
  · obtain ⟨R,hr,hR⟩ := hl.2 w u (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
    refine ⟨R,fun r hmem => mem_around.mpr ⟨w,mem_union_left _ hw,(hR r hmem).1⟩,hr,?_⟩
    intro r hmem
    obtain ⟨er,le⟩ := hR r hmem
    rw [Sym2.eq_swap (a := w) (b := u)] at le
    have edge := Can.edge (hl.1 er) (hl.1 er)
    refine ⟨(edge.rev.add (rp.add (q.use q.sub))).weaken (by linarith),fun hk => ?_⟩
    have hc := h.resolve_right (by omega)
    exact (((lp.mono hl.1).add (Can.edge huw huw)).add edge).weaken (by linarith)
  obtain ⟨hgt,hk⟩ := not_or.mp h
  obtain ⟨s,t,g,o,hs,_,est,nst,lq,_,eq',hg,ho⟩ := q.first (by omega)
  obtain ⟨R,hr,hR⟩ := hl.2 s t est nst
  refine ⟨R,fun r hmem => mem_around.mpr ⟨s,mem_union_right _ hs,(hR r hmem).1⟩,hr,?_⟩
  intro r hmem
  obtain ⟨er,le⟩ := hR r hmem
  have edge := Can.edge (hl.1 er) (hl.1 er)
  obtain ⟨_,_,_,_,_,_,_,_,ll,rr,eq3,_,_,_⟩ := q.cut hs
  refine ⟨(edge.rev.add (rr.use rr.sub)).weaken (by linarith [ll.nn]),fun _ => ?_⟩
  exact (((l.use l.sub).add (lq.mono hl.1)).add edge).weaken (by linarith)

def Tight (G : Graph V) (x y : V) (a : ℝ) := ∀ c, Can G G.E x y c → a ≤ c

omit [Fintype V] in
theorem tight_dist (G : Graph V) (x y : V) : Tight G x y (dist G x y) :=
  fun _ p => p.lower

omit [Fintype V] in
theorem Tight.parts (h : Tight G x z (a+b)) (p : Path G F x y a i A Z)
    (q : Path G F y z b j B Y) : Tight G x y a ∧ Tight G y z b := by
  constructor
  · intro t r
    linarith [h _ (r.add (q.use q.sub))]
  intro t r
  linarith [h _ ((p.use p.sub).add r)]

theorem packing (hl : Light G F d) (p : Path G F x y a i A Z) (h : Tight G x y a) :
    ∃ R ⊆ around F Z, i*d ≤ 3*#R ∧ ∀ r ∈ R, Can G G.E r y a := by
  induction i using Nat.strong_induction_on generalizing x a A Z with
  | h i ih =>
    by_cases hi : i = 0
    · exact ⟨∅,by simp [hi]⟩
    by_cases hs : i ≤ 3
    · obtain ⟨R,sub,hr,good⟩ := block hl p (by omega)
      exact ⟨R,sub,by rw [hr]; exact Nat.mul_le_mul_right _ hs,fun r hr => (good r hr).1⟩
    obtain ⟨u,b,c,j,L,M,U,T,l,q,rfl,rfl,rfl,rfl⟩ := p.split (j := 2) (by omega)
    obtain ⟨v,f,g,k,N,O,I,J,m,t,rfl,rfl,rfl,rfl⟩ := q.split (j := 1) (by omega)
    obtain ⟨R,sR,hr,good⟩ := block hl l (by decide)
    obtain ⟨S,sS,hs',ok⟩ := ih k (by omega) t (((h.parts l q).2.parts m t).2)
    have dis : Disjoint R S := by
      apply disjoint_left.mpr
      intro r hR hS
      have w := h _ (((good r hR).2 le_rfl).add (ok r hS))
      linarith [m.positive (by decide)]
    refine ⟨R ∪ S,?_,?_,?_⟩
    · intro r hmem
      rcases mem_union.mp hmem with hR|hS
      · obtain ⟨w,hw,e⟩ := mem_around.mp (sR hR)
        exact mem_around.mpr ⟨w,mem_union_left _ hw,e⟩
      obtain ⟨w,hw,e⟩ := mem_around.mp (sS hS)
      exact mem_around.mpr ⟨w,mem_union_right _ (mem_union_right _ hw),e⟩
    · rw [card_union_of_disjoint dis,hr,add_mul,add_mul]
      omega
    intro r hmem
    rcases mem_union.mp hmem with hR|hS
    · exact (good r hR).1.add (q.use q.sub)
    exact (ok r hS).weaken (by linarith [l.nn,m.nn])

/-- v5 Theorem 5 with constant 1/3. No connectedness hypothesis. -/
theorem theorem5 (hl : Light G F d) (p : Path G F x y a i A Z) (h : Tight G x y a) :
    i*d ≤ 3*#(around F Z) := by
  obtain ⟨_,sub,hc,_⟩ := packing hl p h
  exact hc.trans (Nat.mul_le_mul_left _ (card_le_card sub))

end WA
