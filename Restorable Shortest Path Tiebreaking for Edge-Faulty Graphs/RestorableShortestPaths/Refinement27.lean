import RestorableShortestPaths.DirectedOverlay

/-! Theorem 27, arXiv:2102.10174v4. New proof supplement. Use one fixed
additive order, independently of the queried endpoints and deleted edges.
The bridge is decided strictly at the second tier. -/
namespace RestorableShortestPaths.AppendixTree.Lower.Refinement27
open Comb DirectedLayer SymmetricWeights
variable {ds : List ℕ} {σ χ : ℕ}

def cap (ds : List ℕ) (σ χ : ℕ) : ℤ :=
  (Fintype.card (Point ds σ χ) : ℤ) * ds.prod

theorem range_cost {t : Point ds σ χ} {p : Route (Point ds σ χ)} (hp : Simple t p) :
    0 ≤ cost penalty p ∧ cost penalty p ≤ cap ds σ χ := by
  constructor
  · clear hp
    induction p with
    | nil => rfl
    | cons a r ih => exact add_nonneg (pen_bounds a).1 ih
  · have hh := List.Nodup.length_le_card hp
    simp only [vertices,List.length_append,List.length_map,List.length_singleton] at hh
    exact (pen_cost_bound _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show p.length ≤ Fintype.card (Point ds σ χ) by omega)) (Int.natCast_nonneg _))

theorem hops_first {t : Point ds σ χ} {p q : Route (Point ds σ χ)}
    (hp : Simple t p) (hq : Simple t q) (lt : p.length < q.length) :
    coarse (cap ds σ χ) penalty p < coarse (cap ds σ χ) penalty q := by
  obtain ⟨h1,h2⟩ := range_cost hp
  have h3 := (range_cost hq).1
  have hlen : (p.length:ℤ)+1 ≤ q.length := by exact_mod_cast lt
  have hmul := mul_le_mul_of_nonneg_left hlen (show 0 ≤ cap ds σ χ+1 by omega)
  rw [mul_add,mul_one] at hmul
  unfold coarse
  omega

theorem strict_lex_iff {s t : Point ds σ χ} {p q : Route (Point ds σ χ)}
    (E F : Route (Point ds σ χ))
    (hp : Walk ((graph ds σ χ).without F) s t p) (hq : Walk ((graph ds σ χ).without F) s t q)
    (sp : Simple t p) (sq : Simple t q) :
    let w := weights (cap ds σ χ) penalty E
    cost w p < cost w q ↔ p.length < q.length ∨
      p.length = q.length ∧ (cost penalty p < cost penalty q ∨
        cost penalty p = cost penalty q ∧ cost (tie E) p < cost (tie E) q) := by
  intro w
  rcases lt_trichotomy p.length q.length with h|h|h
  · exact iff_of_true (coarse_lt hp hq sp sq (hops_first sp sq h)) (.inl h)
  · simp only [h,lt_self_iff_false,false_or,true_and]
    rcases lt_trichotomy (cost penalty p) (cost penalty q) with k|k|k
    · exact iff_of_true (coarse_lt hp hq sp sq (by simp [coarse,h,k])) (.inl k)
    · simp [w,weight_cost,coarse,h,k]
    · exact iff_of_false (not_lt_of_ge (coarse_lt hq hp sq sp (by simp [coarse,h,k])).le)
        (by omega)
  · exact iff_of_false (not_lt_of_ge (coarse_lt hq hp sq sp (hops_first sq sp h)).le)
      (by omega)

/-- No path with the same number of hops can trade a worse bridge for a
better refinement. Even paths through other copies are included. -/
theorem strict_bridge (i : Fin σ) (p : Leaf ds) (x : Fin χ) {r : Route (Point ds σ χ)}
    (hr : Shortest ((graph ds σ χ).without ((failures p).map (arcIn i)))
      (inside i (root p)) (outside x) r) (hne : r ≠ toTarget i p x) :
    cost penalty (toTarget i p x) < cost penalty r := by
  have hq := toTarget_short i p x
  have len : (toTarget i p x).length=r.length :=
    le_antisymm (hq.min _ hr.walk) (hr.min _ hq.walk)
  obtain ⟨v,q,hv,hw,eq⟩ := tight r hr.walk (by simpa [target_length] using len)
  obtain ⟨z,hz⟩ := terminal_iff.mp hv
  have hle := Nat.le_of_not_gt (fun h => survivor hz hw ((rank_before ..).mpr h))
  rcases hle.eq_or_lt with he|hlt
  · obtain rfl := rank_injective he
    obtain rfl : v = tip z := Subtype.ext (by simp [hz])
    have h := (forget_walk z hw).mono ((restricted ds).without_sub _)
    rw [root_val,tip_val] at h
    have hl : (q.map forget).length = z.path.length := by
      simpa [eq,toTarget] using len.symm
    have hmin : Shortest (restricted ds) [] z.word.reverse (q.map forget) :=
      ⟨h,fun _ hw' => hl.trans_le ((Comb.shortest z).min _ hw')⟩
    have ht := congrArg (List.map (promote z)) (Comb.unique z h hmin.simple)
    have hid : promote z ∘ forget = id := by
      funext a
      exact Prod.ext (Subtype.ext (forget_bound z a.1.property)) (Subtype.ext (forget_bound z a.2.property))
    rw [List.map_map,hid,List.map_id] at ht
    exact (hne (by rw [eq,ht]; rfl)).elim
  · rw [toTarget,approach_cost,eq,approach_cost,tip_val,List.reverse_reverse,←hz]
    exact_mod_cast priority_strict ((rank_before ..).mpr hlt)


/-- Strict selection without assuming a coarse choice on any other pair. -/
theorem selected_leaf {E : Route (Point ds σ χ)} (i : Fin σ) (p : Leaf ds) (x : Fin χ)
    {r : Route (Point ds σ χ)}
    (hr : Opt ((graph ds σ χ).without ((failures p).map (arcIn i)))
      (weights (cap ds σ χ) penalty E) (inside i (root p)) (outside x) r) :
    Ends r (inside i (tip p)) (outside x) := by
  have hq := toTarget_short i p x
  by_cases he : r = toTarget i p x
  · exact ⟨_,he⟩
  have len := le_antisymm (hq.min _ hr.shortest.walk) (hr.shortest.min _ hq.walk)
  have h := (strict_lex_iff E _ hq.walk hr.shortest.walk hq.simple hr.shortest.simple).mpr
    (.inr ⟨len,.inl (strict_bridge i p x hr.shortest he)⟩)
  exact (not_lt_of_ge (hr.min _ hq.walk) h).elim

/-- Directed reachable queries minimize exactly the same additive score.
The qualifier on F is directed, so no illegal reverse failure is requested. -/
theorem directed_min {f : ℕ} {ρ : Family (Point ds σ χ)} {E F : Route (Point ds σ χ)}
    {s t : Point ds σ χ}
    (hg : Generates (graph ds σ χ) f (weights (cap ds σ χ) penalty E) ρ)
    (hl : Legal (graph ds σ χ) level F) (hb : F.length ≤ f)
    (hj : Joined (graph ds σ χ) level F s t) :
    let π := select (graph ds σ χ) level ρ
    let w := weights (cap ds σ χ) penalty E
    ∀ q, Path (graph ds σ χ) level F s t q → q ≠ π F s t → cost w (π F s t) < cost w q := by
  intro π w q hq hne
  have hw := ((physical hl).mp hq).1
  have he : π F s t = ρ F s t := (selected (fun ha => step_level ha) hg.rpts hl hb hj).1
  rw [he] at hne ⊢
  exact lt_of_not_ge fun h => hne (((hg F hl.1 hb).hit hw.reach).unique _ hw h)

def Both (n s f b : ℕ) : Prop :=
  ∃ (ds : List ℕ) (k χ : ℕ) (S : Finset (Point ds k χ)) (E : Route (Point ds k χ)) (ρ : Family (Point ds k χ)),
    let G := graph ds k χ
    let π := select G level ρ
    let H := graphOf (overlay G ρ f S)
    Fintype.card (Point ds k χ) = n ∧ S.card = s ∧
    Covers G E ∧ Generates G f (weights (cap ds k χ) penalty E) ρ ∧
    RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ SetIndexed G f ρ ∧
    (∀ F, Valid G F → F.length ≤ f → Symmetric (G.without F) (ρ F)) ∧
    Preserver G H S Finset.univ f ∧ b ≤ (edges H).card ∧
    Properties G level f π ∧ Preserves G level f S (arcs G level f π S) ∧
    b ≤ (arcs G level f π S).card

theorem fit {n s f : ℕ} (seed : Leaf ds) (hf : ds.length ≤ f)
    (hk : σ ≤ s) (hs : s ≤ n) (hn : σ*(nodes ds).card+χ=n) :
    Both n s f (σ*ds.prod*χ) := by
  classical
  let G := graph ds σ χ
  have size : Fintype.card (Point ds σ χ) = n := vertices_count.trans hn
  obtain ⟨S,sub,_,hS⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (sources σ χ seed)) ((sources_card seed).trans_le hk) (by simpa [size] using hs)
  obtain ⟨E,hE⟩ := finiteVertices.edges G
  have hM : 0 ≤ cap ds σ χ := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  obtain ⟨ρ,hg,hr,hs',hc,hy⟩ := SymmetricWeights.family G E hE _ hM penalty
    (fun a => (pen_bounds a).1) pen_sym (fun _ hp => (range_cost hp).2) f
  let π := select G level ρ
  have gr : Graded G level := fun h => step_level h
  have pr := properties gr hr hc hs' hg.setIndexed
  have src (i : Fin σ) (p : Leaf ds) : inside i (root p) ∈ S :=
    sub (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg (inside i) (root_eq seed p)⟩)
  refine ⟨ds,σ,χ,S,E,ρ,size,hS,hE,hg,hr,hs',hc,hg.setIndexed,hy,sourcewise hr hc S,?_,
    pr,preserves pr S,?_⟩
  · let H := graphOf (overlay G ρ f S)
    have included (a : Pairs ds σ χ) : bridge a ∈ edges H := by
      obtain ⟨i,w,x⟩ := a
      let p := leafOf w
      let F : Route (Point ds σ χ) := (failures p).map (arcIn i)
      have hv : Valid G F := lift_valid _ _ (failures_valid p)
      have budget : F.length ≤ f := by simpa [F,failures] using (actual_fault_budget p).trans hf
      have hj := (toTarget_walk i p x).reach
      have hsel := (hg F hv budget).hit hj
      have ending := selected_leaf i p x hsel
      apply mem_edges.mpr
      refine ⟨by simp [inside,outside],Or.inl (mem_overlay.mpr ⟨inside i (root p),?_,F,hv,budget,hj,ending⟩)⟩
      exact src i p
    have hle := Finset.card_le_card (show Finset.univ.image (@bridge ds σ χ) ⊆ edges H by
      intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      exact included a)
    rw [Finset.card_image_of_injective _ bridge_injective] at hle
    simpa [Pairs,terminals_card,Nat.mul_assoc] using hle
  · let key : Pairs ds σ χ → Arc (Point ds σ χ) := fun z => (inside z.1 (tip (leafOf z.2.1)),outside z.2.2)
    have inj : Function.Injective key := fun a b h => bridge_injective (congrArg undirected h)
    have included (a : Pairs ds σ χ) : key a ∈ arcs G level f π S := by
      obtain ⟨i,w,x⟩ := a
      let p := leafOf w
      let F := directedFaults (χ := χ) i p
      have lv := directed_legal (χ := χ) i p
      have budget : F.length≤f := by simpa [F,directedFaults,failures] using (actual_fault_budget p).trans hf
      have hj : Joined G level F (inside i (root p)) (outside x) := ⟨_,witness_dir i p x⟩
      refine mem_arcs.mpr ⟨inside i (root p),src i p,outside x,F,lv,budget,hj,?_⟩
      have hu := ((physical lv).mp (witness_dir i p x)).1.reach
      have hopt := (hg F lv.1 budget).hit hu
      have hforced := selected_leaf i p x (E:=E) (r:=ρ F (inside i (root p)) (outside x))
        (by simpa only [F,directedFaults,same_deletion] using hopt)
      rw [show π F (inside i (root p)) (outside x)=_ from (selected gr hr lv budget hj).1]
      exact hforced.mem
    have hh := Finset.card_le_card (show Finset.univ.image key ⊆ arcs G level f π S by
      intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      exact included a)
    rw [Finset.card_image_of_injective _ inj] at hh
    simpa [Pairs,terminals_card,Nat.mul_assoc] using hh

/- Adapt the integer sizing method of ExactOrderLower to Appendix B's
different width sequence, leaf exponent and two selected overlays. -/
theorem width {B n f : ℕ} (hb : 1 ≤ B) (hn : 2*B ≤ n) :
    ∃ t : ℕ, 1 ≤ t ∧ 2*B*t^(f+1) ≤ n ∧ n < 2*B*(t+1)^(f+1) := by
  have ex : ∃ z : ℕ, n < 2*B*z^(f+1) := by
    refine ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self n) ?_⟩
    have hz : n+1 ≤ (n+1)^(f+1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0<n+1) (by omega : 1≤f+1)
    exact hz.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he] at h; simp at h
  | succ t =>
    rw [he] at h
    have ht : 1 ≤ t := by
      by_contra! h0
      rw [show t=0 by omega] at h
      simp at h
      omega
    exact ⟨t,ht,le_of_not_gt (Nat.find_min ex (by omega : t < Nat.find ex)),h⟩


def loss (f : ℕ) : ℕ := 6*(f+1) + 2^(2^f-1)*2^(2^f)
def multiplier (f : ℕ) : ℕ := 4*(f+1)*loss f

theorem exact_scale {n : ℕ} (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hs : σ ≤ n) (f : ℕ) :
    let B := f+1
    let a := 2^f-1
    ∃ t m : ℕ, Both n σ f m ∧ n ≤ 2*(σ*B*t^(a+1)) ∧
      σ*t^a*(σ*B*t^(a+1)) ≤ loss f*m := by
  intro B a
  have ha1 : a+1=2^f := Nat.sub_add_cancel (Nat.two_pow_pos f)
  have hLoss : loss f = 6*B + 2^a*2^(a+1) := by rw [ha1]; rfl
  rw [hLoss]
  have hb : 1 ≤ B := by unfold B; omega
  by_cases small : 2*(σ*B) ≤ n
  · obtain ⟨t,ht,ok,large⟩ := width (f:=a) (Nat.mul_pos hσ hb) small
    let ds := widths t f
    let c := σ*(nodes ds).card
    let χ := n-c
    have ha : c ≤ σ*B*t^(a+1) := by
      simpa only [c,ds,B,Nat.mul_assoc,ha1] using Nat.mul_le_mul_left σ (widths_vertices ht f)
    rw [Nat.mul_assoc 2] at ok
    have hc : σ*B*t^(a+1) ≤ χ := by unfold χ; omega
    have fit' : Both n σ f (σ*t^a*χ) := by
      simpa only [widths_product] using fit (firstLeaf ht f) (by simp [ds] : ds.length ≤ f)
        le_rfl hs (show c+χ=n by unfold χ; omega)
    refine ⟨t+1,_,fit',by rw [← Nat.mul_assoc 2]; exact large.le,?_⟩
    have cmp (i : ℕ) : (t+1)^i ≤ 2^i*t^i := by
      rw [←mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have left := cmp a
    have right := cmp (a+1)
    have l : σ*(t+1)^a ≤ 2^a*(σ*t^a) := by
      rw [mul_left_comm (2^a)]; exact Nat.mul_le_mul_left σ left
    have r : σ*B*(t+1)^(a+1) ≤ 2^(a+1)*χ := by
      calc
        _ ≤ σ*B*(2^(a+1)*t^(a+1)) := Nat.mul_le_mul_left _ right
        _ = 2^(a+1)*(σ*B*t^(a+1)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hc
    apply (Nat.mul_le_mul l r).trans
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  · let k := min σ (n/2)
    let χ := n-k
    have fit' : Both n σ f (k*χ) := by
      have size : k*(nodes []).card+χ=n := by simp [nodes,χ,k]; omega
      simpa using fit .stop (by simp : ([] : List ℕ).length ≤ f) (min_le_left ..) hs size
    refine ⟨1,_,fit',by simpa using (by omega : n ≤ 2*(σ*B)),?_⟩
    have hk : σ ≤ 3*k := by unfold k; omega
    have hc : σ ≤ 2*χ := by unfold χ k; omega
    simp only [one_pow,mul_one]
    calc
      _ ≤ (3*k)*((2*χ)*B) := Nat.mul_le_mul hk (Nat.mul_le_mul_right B hc)
      _ = 6*B*(k*χ) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)


/-- Both variants of Theorem 27, for every order n ≥ 2 including σ = 0
and f = 0. The same edge enumeration and score work for both variants.
The bound is raised to the positive integer power A = 2^f. -/
theorem theorem27 {n : ℕ} (hn : 2 ≤ n) (hs : σ ≤ n) (f : ℕ) :
    let A := 2^f
    ∃ m : ℕ, Both n σ f m ∧ n^(2*A-1)*σ ≤ (multiplier f*m)^A := by
  intro A
  by_cases hz : σ = 0
  · subst σ
    refine ⟨_,fit (σ := 0) (χ := n) .stop (by simp) le_rfl hs (by simp),by simp⟩
  obtain ⟨t,m,pr,le,hm⟩ := exact_scale hn (by omega : 1 ≤ σ) hs f
  refine ⟨m,pr,?_⟩
  let a := 2^f-1
  have ha : A = a+1 := (Nat.sub_add_cancel (Nat.two_pow_pos f)).symm
  have bound := power_lower σ (f+1) t a (σ*(f+1)*t^(a+1)) n _ (by omega) rfl le hm
  rw [ha,show 2*(a+1)-1=2*a+1 by omega,multiplier,Nat.mul_assoc (4*(f+1))]
  exact bound

end RestorableShortestPaths.AppendixTree.Lower.Refinement27
