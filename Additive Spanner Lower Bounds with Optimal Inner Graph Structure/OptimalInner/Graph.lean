import OptimalInner.OuterBounds
import Mathlib.Data.Finset.Max

/-! Connection between the pruned graph, unordered edges and the actual
critical paths. Bounds on integral counts are stated without hidden constants. -/
namespace OptimalInner.Outer

variable {a r : ℤ} {D : Finset (ℤ × ℤ)} {d d' : Label}

noncomputable def trace (a r : ℤ) (d : Label) :=
  (Finset.range (steps a r d + 1)).image (atV d)

theorem trace_mem {p : Vertex} :
    p ∈ trace a r d ↔ ∃ i ≤ steps a r d, atV d i = p := by
  simp [trace, Finset.mem_image, Nat.lt_succ_iff]

theorem intersection (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D)
    (h : d ∈ family a r D) (h' : d' ∈ family a r D) (ne : d ≠ d') :
    (trace a r d ∩ trace a r d').card ≤ 2 := by
  let S := (Finset.range (steps a r d + 1)).filter (fun i => atV d i ∈ trace a r d')
  by_cases hs : S.Nonempty
  · let i := S.min' hs
    obtain ⟨k,-,hk⟩ := trace_mem.mp (Finset.mem_filter.mp (S.min'_mem hs)).2
    suffices trace a r d ∩ trace a r d' ⊆ {atV d i, atV d (i+1)} from
      (Finset.card_le_card this).trans Finset.card_le_two
    intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_inter.mp hp
    obtain ⟨j,hj,rfl⟩ := trace_mem.mp hp
    obtain ⟨l,-,hl⟩ := trace_mem.mp hp'
    have hij : i ≤ j := S.min'_le _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hp'⟩)
    by_cases sep : i+2 ≤ j
    · obtain ⟨⟨p₁,z₁⟩,-⟩ := family_iff.mp h
      obtain ⟨⟨p₂,z₂⟩,-⟩ := family_iff.mp h'
      obtain ⟨hx,hy⟩ := hd _ z₁
      obtain ⟨hu,hv⟩ := hd _ z₂
      obtain ⟨ep,ex,ey⟩ := claim_4_5 hr hx hy hu hv (start_info hr ha p₁).1
        (start_info hr ha p₂).1 hk.symm hl.symm sep
      exact False.elim (ne (Prod.ext ep (Prod.ext ex ey)))
    · rcases (show j = i ∨ j = i+1 by omega) with rfl | rfl <;> simp
  · have he : trace a r d ∩ trace a r d' = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hp'⟩ := Finset.mem_inter.mp hp
      obtain ⟨j,hj,rfl⟩ := trace_mem.mp hp
      exact hs ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp'⟩⟩
    rw [he, Finset.card_empty]
    omega

theorem edge_iff {p q : Vertex} :
    Edge a r D p q ↔ ({p,q} : Finset Vertex) ∈ undirected a r D := by
  constructor
  · rintro (⟨w,he,rfl⟩ | ⟨w,he,rfl⟩)
    · exact Finset.mem_image.mpr ⟨_,he,rfl⟩
    · exact Finset.mem_image.mpr ⟨_,he,Finset.pair_comm ..⟩
  · intro h
    obtain ⟨⟨p',w⟩,he,eq⟩ := Finset.mem_image.mp h
    have e := congrArg (fun s : Finset Vertex => (s : Set Vertex)) eq
    simp only [endpointsOf, Finset.coe_insert, Finset.coe_singleton] at e
    rcases Set.pair_eq_pair_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨_,he,rfl⟩
    · exact Or.inr ⟨_,he,rfl⟩

structure Realization (a r : ℤ) (D : Finset (ℤ × ℤ)) : Prop where
  graph : ∀ p q, Edge a r D p q → p ∈ vertices a r ∧ q ∈ vertices a r ∧
    p.side ≠ q.side ∧ Edge a r D q p
  ports : ∀ e ∈ undirected a r D, ∃ d ∈ family a r D, ∃ i < steps a r d,
    ({atV d i,atV d (i+1)} : Finset Vertex) = e
  simple : ∀ d ∈ family a r D, Function.Injective (atV d)
  walk : ∀ d ∈ family a r D, ∀ i < steps a r d, Edge a r D (atV d i) (atV d (i+1))
  lengths : ∀ d ∈ family a r D,
    a ≤ 4*r*(steps a r d : ℤ) ∧ r*(steps a r d : ℤ) ≤ 4*a
  shortest : ∀ d ∈ family a r D, ∀ (m : ℕ) (π : ℕ → Vertex),
    (∀ i < m, Edge a r D (π i) (π (i+1))) → π 0 = d.1 →
    π m = atV d (steps a r d) → m ≤ steps a r d →
    m = steps a r d ∧ ∀ i ≤ m, π i = atV d i
  overlap : ∀ d ∈ family a r D, ∀ d' ∈ family a r D, d ≠ d' →
    (trace a r d ∩ trace a r d').card ≤ 2
  distinct : ∀ d ∈ family a r D, ∀ d' ∈ family a r D, trace a r d = trace a r d' → d = d'

theorem realize (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D) : Realization a r D := by
  have inj : ∀ d ∈ family a r D, Function.Injective (atV d) := by
    intro d h i j he
    obtain ⟨hx,hy⟩ := hd _ (family_iff.mp h).1.2
    exact (z_mono hr hx hy d.1).injective (congrArg Vertex.z he)
  refine ⟨?_,?_,inj,fun _ h _ hi => retained h hi,?_,
    fun _ h _ π => retained_shortest hr ha hd h π,
    fun _ h _ h' => intersection hr ha hd h h',?_⟩
  · intro p q e
    have rev : Edge a r D q p := Or.symm e
    rcases e with ⟨w,he,rfl⟩ | ⟨w,he,rfl⟩
    · obtain ⟨hp,hq,-⟩ := arc_info hr ha hd he
      exact ⟨hp,hq,by rw [side_advance]; cases p.side <;> decide,rev⟩
    · obtain ⟨hq,hp,-⟩ := arc_info hr ha hd he
      exact ⟨hp,hq,by rw [side_advance]; cases q.side <;> decide,rev⟩
  · intro e he
    obtain ⟨arc',h,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d,hd',i,hi,rfl⟩ := arc_iff.mp h
    exact ⟨d,hd',i,hi,rfl⟩
  · intro d h
    obtain ⟨⟨hp,hz⟩,lower⟩ := family_iff.mp h
    refine ⟨lower,?_⟩
    rw [steps,Nat.cast_mul,Nat.cast_ofNat]
    exact steps_upper (hd _ hz).1 (start_info hr ha hp).2 _
  · intro d h d' h' eq
    by_contra hn
    have small := intersection hr ha hd h h' hn
    rw [← eq,Finset.inter_self,trace,Finset.card_image_of_injective _ (inj d h),
      Finset.card_range] at small
    have hle : (steps a r d : ℤ) ≤ 1 := by omega
    linarith [(family_iff.mp h).2,mul_le_mul_of_nonneg_left hle hr.le]

theorem theorem_4_1 (hr : 4 ≤ r) (ha : 8*r ≤ a) :
    Realization a r (dirs r) ∧
    ((vertices a r).card : ℤ) = 2*a^3*r ∧
    (a^3*r^2 ≤ 32768*((undirected a r (dirs r)).card : ℤ) ∧
      ((undirected a r (dirs r)).card : ℤ) ≤ 2*a^3*r^2) ∧
    (a^2*r^4 ≤ 4096*((family a r (dirs r)).card : ℤ) ∧
      ((family a r (dirs r)).card : ℤ) ≤ a^2*r^4) :=
  ⟨realize (by omega) ha (valid_dirs r), vertices_exact hr ha, unstriped_edges hr ha,
    unstriped_paths hr ha⟩

end OptimalInner.Outer
