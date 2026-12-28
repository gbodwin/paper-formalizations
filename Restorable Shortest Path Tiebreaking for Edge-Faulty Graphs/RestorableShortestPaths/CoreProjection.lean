import RestorableShortestPaths.CoreTrace

/-!
# Deleting distant failures from a suffix query

A failure recorded at index at least L cannot occur on any walk of at most
L arcs ending at the target in that intermediate graph. This remains true
after further deletions. Thus all such failures can be dropped, newest
first. Stability recovers the identical chosen suffix for the smaller set.
-/

namespace RestorableShortestPaths.Counting

universe u

variable {V : Type u} {G : Graph V} {ρ : Family V} {s t x y z : V} {f k L : Nat}
  {R F F' p q a b : Route V} {e : Arc V} {I : List Nat}

def high (L : Nat) (I : List Nat) : Nat := (I.filter (fun i => decide (L ≤ i))).length

@[simp] theorem high_nil : high L [] = 0 := rfl

theorem high_cons {i : Nat} : high L (i :: I) = high L I + (if L ≤ i then 1 else 0) := by
  by_cases h : L ≤ i <;> simp [high,h]

private theorem avoids_far (hp : Shortest G s t (a ++ e :: b)) (hl : L ≤ b.length)
    (hw : Walk G x t q) (hq : q.length ≤ L) : Avoids q e := by
  obtain ⟨u,v⟩ := e
  obtain ⟨w,hpre,hsuf⟩ := hp.walk.split
  obtain ⟨rfl,hadj,hb⟩ := hsuf.uncons
  have h₁ := hp.right hpre hsuf
  have h₂ := h₁.right (Walk.single hadj) hb
  constructor
  · intro he
    obtain ⟨c,d,rfl,_,_,hd⟩ := hw.cutArc he
    have := h₂.min _ hd
    simp only [List.length_append,List.length_cons] at hq
    omega
  · intro he
    obtain ⟨c,d,rfl,_,_,hd⟩ := hw.cutArc he
    have hh := h₁.min _ hd
    simp only [List.length_append,List.length_cons] at hq hh
    omega

/-- An explicit partition of the chain, including an ordering in which
the deleted edges can later be reintroduced by stability. -/
theorem Chain.partition (h : Chain G ρ s t F I) (L : Nat) :
    ∃ R K, Valid G R ∧ Valid G K ∧ R.length = high L I ∧
      (R ++ K).length = F.length ∧ G.without (R ++ K) = G.without F ∧
      ∀ x q, Walk (G.without K) x t q → q.length ≤ L → Walk (G.without F) x t q := by
  induction h with
  | nil => exact ⟨[],[],by simp [Valid],by simp [Valid],rfl,rfl,rfl,fun _ _ hw _ => hw⟩
  | @step F I a b e i hc hp he hi ih =>
    obtain ⟨R,K,hR,hK,hr,hlen,hg,hprop⟩ := ih
    rw [he] at hp
    have hadj := G.without_sub F (hp.walk.mem_adj
      (List.mem_append_right a List.mem_cons_self))
    by_cases hfar : L ≤ i
    · refine ⟨e::R,K,hR.cons hadj,hK,?_,?_,?_,?_⟩
      · rw [List.length_cons,hr,high_cons,ite_eq_left hfar]
      · rw [List.cons_append,List.length_cons,hlen,List.length_cons]
      · rw [List.cons_append,Graph.without_cons,hg,Graph.without_cons]
      · intro x q hw hq
        have hw' := hprop x q hw hq
        exact hw'.delete (avoids_far hp (hi ▸ hfar) hw' hq)
    · refine ⟨R,e::K,hR,hK.cons hadj,?_,?_,?_,?_⟩
      · rw [hr,high_cons,ite_eq_right hfar,Nat.add_zero]
      · simp only [List.length_append,List.length_cons] at hlen ⊢
        omega
      · rw [Graph.commute_failure,hg,Graph.without_cons]
      · intro x q hw hq
        rw [Graph.without_cons] at hw
        exact (hprop x q hw.of_delete.1 hq).delete hw.of_delete.2

theorem Chain.no_high_of_short (h : Chain G ρ s t F I)
    (hw : Walk (G.without F) s t q) (hl : q.length ≤ L) : high L I = 0 := by
  induction h with
  | nil => rfl
  | @step F I a b e i hc hp he hi ih =>
    rw [Graph.without_cons] at hw
    have hw' := hw.of_delete.1
    have hle := hp.min _ hw'
    rw [he,List.length_append,List.length_cons] at hle
    rw [high_cons,ih hw',ite_eq_right (by omega)]

theorem Chain.reduce (h : Chain G ρ s t F I) (hr : RPTS G f ρ)
    (hs : Stable G f ρ) (hi : SetIndexed G f ρ) (hf : F.length ≤ f) (L : Nat) :
    ∃ K, Valid G K ∧ K.length + high L I = F.length ∧
      ∀ x q, Walk (G.without F) x t q → q.length ≤ L →
        Reach (G.without K) x t ∧ ρ K x t = ρ F x t := by
  obtain ⟨R,K,hR,hK,hrlen,hlen,hg,hprop⟩ := h.partition L
  have hl : K.length + high L I = F.length := by
    rw [List.length_append,hrlen] at hlen
    omega
  refine ⟨K,hK,hl,?_⟩
  intro x q hw hq
  rw [← hg] at hw
  have hw' := hw.mono (G.without_more R K)
  refine ⟨hw'.reach,?_⟩
  have hp := (hr K hK (by omega)).hit hw'.reach
  have hpre := hprop x _ hp.walk ((hp.min _ hw').trans hq)
  rw [← hg] at hpre
  have hv := valid_append.mpr ⟨hR,hK⟩
  have hf' := hlen.le.trans hf
  rw [← hs.prepend hv hf' hpre, hi _ _ hv hf' h.valid hf hg]

private theorem ends_suffix (he : Ends (p ++ q) x t) (hne : q ≠ []) : Ends q x t := by
  unfold Ends at he ⊢
  rw [← List.getLast?_eq_some_iff] at he ⊢
  rwa [List.getLast?_append_of_ne_nil _ hne] at he

variable [Fintype V]

/-- The possible sources of a particular last arc when at most k faults
are allowed. This set is used for an exact, deterministic covering count. -/
noncomputable def support (G : Graph V) (ρ : Family V) (k : Nat) (t x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => Pred G ρ k {z} t x)

@[simp] theorem mem_support : z ∈ support G ρ k t x ↔ Pred G ρ k {z} t x := by
  classical
  simp [support]

private theorem suffix_pred (h : Chain G ρ s t F I) (hr : RPTS G f ρ)
    (hs : Stable G f ρ) (hi : SetIndexed G f ρ) (hc : FamilyConsistent G f ρ)
    (hf : F.length ≤ f) (hj : Reach (G.without F) s t) (he : Ends (ρ F s t) x t)
    (ht : ρ F s t = p ++ q) (hl : q.length ≤ L) (hz : z ∈ q.map Prod.fst)
    (hk : F.length ≤ k + high L I) : z ∈ support G ρ k t x := by
  obtain ⟨K,hK,hlen,hprop⟩ := h.reduce hr hs hi hf L
  have hw := ((hr F h.valid hf).hit hj).walk
  rw [ht] at hw he
  obtain ⟨⟨z',y⟩,ha,hz'⟩ := List.mem_map.mp hz
  change z' = z at hz'
  subst z'
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp ha
  rw [← List.append_assoc] at hw he
  obtain ⟨w,hpre,hsuf⟩ := hw.split
  obtain ⟨rfl,_,_⟩ := hsuf.uncons
  have hsmall : ((w,y) :: b).length ≤ L := by
    rw [List.length_append] at hl
    omega
  obtain ⟨hre,heq⟩ := hprop w _ hsuf hsmall
  have hsel : ρ F w t = (w,y) :: b := by
    apply hc F h.valid hf hpre hsuf (.nil _)
    rw [List.append_nil,List.append_assoc]
    exact ht
  rw [mem_support]
  refine ⟨w,Finset.mem_singleton_self _,K,hK,by omega,hre,?_⟩
  rw [heq,hsel]
  exact ends_suffix he (by simp)

/-- If enough distant failures occur, every one of the last L departure
vertices witnesses the same final arc with a smaller fault budget. -/
theorem Chain.many_sources (h : Chain G ρ s t F I) (hr : RPTS G f ρ)
    (hs : Stable G f ρ) (hi : SetIndexed G f ρ) (hc : FamilyConsistent G f ρ)
    (hf : F.length ≤ f) (hj : Reach (G.without F) s t) (he : Ends (ρ F s t) x t)
    (hk : f ≤ k + high L I) (hkf : k < f) : L ≤ (support G ρ k t x).card := by
  classical
  have hp := (hr F h.valid hf).hit hj
  have hlong : L < (ρ F s t).length := by
    by_contra! hle
    have := h.no_high_of_short hp.walk hle
    omega
  let i := (ρ F s t).length - L
  let p := (ρ F s t).take i
  let q := (ρ F s t).drop i
  have hq : q.length = L := by
    unfold q i
    rw [List.length_drop]
    omega
  have ht : ρ F s t = p ++ q := (List.take_append_drop i _).symm
  have hsimp := hp.simple
  unfold Simple vertices at hsimp
  rw [ht,List.map_append,List.append_assoc] at hsimp
  have hnd : (q.map Prod.fst).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hsimp).2.1).1
  have hsub : (q.map Prod.fst).toFinset ⊆ support G ρ k t x := by
    intro z hz
    exact suffix_pred h hr hs hi hc hf hj he ht hq.le (List.mem_toFinset.mp hz) (by omega)
  have hh := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd,List.length_map,hq] at hh

end RestorableShortestPaths.Counting
