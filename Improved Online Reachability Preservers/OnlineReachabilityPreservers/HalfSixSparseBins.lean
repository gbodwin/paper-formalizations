import OnlineReachabilityPreservers.HalfSixScaleChoice

/-! Charge score bins to the selected positions and the coarse grid. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n L K : ℕ}

-- Number of tags equals the size of the score alphabet plus at most
-- one extra tag per full group of L selected positions.
private theorem sparse_bins {t : Finset (Fin n)} (pos : 0 < L)
    (score : Fin n → Fin (K+1)) :
    ∃ tag : Fin n → ℕ, (∀ i, tag i < K + t.card/L + 1) ∧
      (∀ k, (t.filter fun i => tag i = k).card ≤ L) ∧
      (∀ i j, tag i = tag j → score i = score j) := by
  let B := Fin (K + 1)
  let bins (b : B) := t.filter fun i => score i = b
  let rank (i : Fin n) := (predecessors (bins (score i)) i).card / L
  let idx (i : Fin n) : BlockIndex bins L := ⟨score i,rank i,by
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _))⟩
  let tag (i : Fin n) := (Fintype.equivFin _ (idx i)).val
  have identify {i j} (eq : tag i = tag j) : idx i = idx j :=
    (Fintype.equivFin _).injective (Fin.ext eq)
  have same (i j) (eq : tag i = tag j) : score i = score j :=
    congrArg (fun k : BlockIndex bins L => k.fst) (identify eq)
  refine ⟨tag,?_,?_,same⟩
  · have sum : ∑ b : B, (bins b).card = t.card :=
      (card_eq_sum_card_fiberwise (f := score) (t := univ) (fun _ _ => mem_univ _)).symm
    have div : (∑ b : B, (bins b).card / L) ≤ t.card / L := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [sum_mul]
      exact (sum_le_sum (fun b _ => Nat.div_mul_le_self (bins b).card L)).trans
        sum.le
    intro i
    apply lt_of_lt_of_le (Fintype.equivFin _ (idx i)).isLt
    rw [Fintype.card_lex,Fintype.card_sigma]
    have count (b : B) : Fintype.card (Fin (blockCount (bins b) L)) = (bins b).card / L + 1 := Fintype.card_fin _
    simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
    rw [show Fintype.card B = K + 1 from Fintype.card_fin _]
    omega
  · intro k
    by_cases found : ∃ i, tag i = k
    · obtain ⟨i,rfl⟩ := found
      refine (card_le_card ?_).trans (orderBlock_card (bins (score i)) pos (rank i))
      intro j hj
      obtain ⟨jt,eq⟩ := mem_filter.mp hj
      have key := same j i eq
      have r : rank j = rank i :=
        congrArg (fun z : BlockIndex bins L => z.snd.val) (identify eq)
      unfold rank at r
      rw [key] at r
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨jt,key⟩,r⟩
    · push Not at found
      simp [found]

/-- At any monotone coordinate, keep a fifth and grant a score block
exclusive access to each retained position it contains. The coordinate
needs bounded occupancy only on the candidates. -/
theorem halfSix_sparse_tags (s : Finset (Fin n)) (pos : 0 < L)
    (a b : Fin n → Fin (K+1)) (load : ∀ k, (s.filter fun x => a x = k).card ≤ L) :
    ∃ t ⊆ s, s.card ≤ 5*t.card ∧
      ∃ tag : Fin n → Fin (K + s.card/L + 1),
      (∀ k, (t.filter fun i => tag i = k).card ≤ L) ∧
      (∀ x ∈ t, ∀ y ∈ t, tag x = tag y → b x = b y) ∧
      (∀ x ∈ t, ∀ y ∈ t, a x = b y → tag x = tag y) := by
  obtain ⟨t,sub,mass,near | far⟩ := exists_fifth_equal_or_cut s a b
  · let tag (x : Fin n) : Fin (K + s.card/L + 1) := ⟨(a x).val,(a x).isLt.trans_le (Nat.succ_le_succ (Nat.le_add_right ..))⟩
    refine ⟨t,sub,mass,tag,?_,?_,?_⟩
    · intro k
      by_cases h : ∃ x, tag x = k
      · obtain ⟨x,rfl⟩ := h
        refine (card_le_card ?_).trans (load (a x))
        intro y hy
        obtain ⟨on,eq⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨sub on,Fin.ext (congrArg (Fin.val (n := K+s.card/L+1)) eq)⟩
      push Not at h
      simp [h]
    · intro x hx y hy eq
      rw [← near x hx,← near y hy]
      exact Fin.ext (congrArg (Fin.val (n := K+s.card/L+1)) eq)
    · intro x _ y hy eq
      rw [← near y hy] at eq
      exact Fin.ext (congrArg (Fin.val (n := K+1)) eq)
  · obtain ⟨f,range,fit,same⟩ := sparse_bins (t := t) pos b
    have size := Nat.div_le_div_right (c := L) (card_le_card sub)
    let tag (x : Fin n) : Fin (K+s.card/L+1) := ⟨f x,by have := range x; omega⟩
    refine ⟨t,sub,mass,tag,?_,fun x _ y _ e => same x y (congrArg Fin.val e),
      fun x hx y hy eq => (far x hx y hy eq).elim⟩
    intro k
    refine (card_le_card ?_).trans (fit k.val)
    intro x hx
    obtain ⟨on,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨on,congrArg Fin.val eq⟩

/-- Refine the coarse grid only where the retained positions need it.
The sum of two monotone ranks records both partitions without their
Cartesian product. -/
theorem halfSix_compressed_grid (path : List (Fin n)) (s : Finset (Fin n))
    (sub : s ⊆ path.toFinset) (pos : 0 < L) (g : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ u ≤ path.length, f u ≤ path.length/L/g + s.card/L) ∧
      (∀ u v, f u = f v → u/L/g = v/L/g) ∧
      ∀ k, (s.filter fun x => f (path.idxOf x) = k).card ≤ L := by
  let S := s.image path.idxOf
  let rank (u : ℕ) := (predecessors S u).card / L
  let block (u : ℕ) := u/L/g
  have m : Monotone rank := fun _ _ le => Nat.div_le_div_right (predecessor_count_mono S le)
  have b : Monotone block := fun _ _ le => Nat.div_le_div_right (Nat.div_le_div_right le)
  have both (u v) (e : block u + rank u = block v + rank v) :
      block u = block v ∧ rank u = rank v := by
    rcases le_total u v with h | h <;> have := m h <;> have := b h <;> omega
  refine ⟨fun u => block u + rank u,b.add m,?_,fun u v e => (both u v e).1,?_⟩
  · intro u hu
    exact Nat.add_le_add (b hu) (Nat.div_le_div_right ((card_filter_le S _).trans card_image_le))
  · intro k
    by_cases has : ∃ u, block u + rank u = k
    · obtain ⟨u,rfl⟩ := has
      refine (card_le_card_of_injOn path.idxOf (t := orderBlock S L (rank u)) ?_ ?_).trans
        (orderBlock_card _ pos _)
      · intro x hx
        obtain ⟨on,e⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem _ on,(both _ _ e).2⟩
      · intro x hx y _ eq
        exact (List.idxOf_inj (List.mem_toFinset.mp (sub (mem_filter.mp hx).1))).mp eq
    push Not at has
    simp [has]

end OnlineReachabilityPreservers
