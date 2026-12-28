import RestorableShortestPaths.CoreProjection

/-!
# Two finite counting lemmas for the overlay bound

1. If the j-th largest index is below C^(2^(f−j)), encode it in that
range and record where to reinsert it. No factorial dependence is hidden
in the exponent of n.
2. If every object has at least L possible witnesses among n vertices,
a set of at most 2n/L vertices covers at least half the objects. We use
a deterministic greedy count, so no probability or union bound over paths
is needed.
-/

namespace RestorableShortestPaths.Counting

variable {C f k L : Nat} {I : List Nat}

def radius (C k : Nat) : Nat := C ^ (2 ^ k)

def Small (C f : Nat) (I : List Nat) : Prop :=
  I.length ≤ f ∧ ∀ k < f, k + high (radius C k) I < f

def splice (a i : Nat) (I : List Nat) : List Nat := I.take i ++ a :: I.drop i

def codes (C : Nat) : Nat → Finset (List Nat)
  | 0 => {[]}
  | f+1 => insert [] ((Finset.range (radius C f)).biUnion (fun a =>
      (Finset.range (f+1)).biUnion (fun i => (codes C f).image (splice a i))))

private theorem high_append (L : Nat) (A B : List Nat) :
    high L (A ++ B) = high L A + high L B := by simp [high]

private theorem high_zero (h : ∀ i ∈ I, i < L) : high L I = 0 := by
  unfold high
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]
  rfl

theorem Small.mem (h : Small C f I) : I ∈ codes C f := by
  induction f generalizing I with
  | zero =>
    have hi := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h.1)
    simp [hi,codes]
  | succ f ih =>
    rw [codes,Finset.mem_insert]
    by_cases hnil : I = []
    · exact Or.inl hnil
    right
    have hne : I.toFinset.Nonempty := by
      cases I with
      | nil => contradiction
      | cons x xs => exact ⟨x,List.mem_toFinset.mpr List.mem_cons_self⟩
    obtain ⟨a,ha,hmax⟩ := I.toFinset.exists_max_image id hne
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp ha)
    have hlen := h.1
    simp only [List.length_append,List.length_cons] at hlen
    have hsmall : a < radius C f := by
      have hh := h.2 f (by omega)
      rw [high_append,high_cons] at hh
      split at hh <;> omega
    have htail : Small C f (A ++ B) := by
      refine ⟨by rw [List.length_append]; omega,?_⟩
      intro k hk
      by_cases hk' : radius C k ≤ a
      · have hh := h.2 k (by omega)
        rw [high_append,high_cons,ite_eq_left hk'] at hh
        rw [high_append]
        omega
      · have hzero : high (radius C k) (A ++ B) = 0 := by
          apply high_zero
          intro i hi
          have hi' : i ∈ A ++ a :: B := by
            rcases List.mem_append.mp hi with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
          have hle : i ≤ a := hmax _ (List.mem_toFinset.mpr hi')
          omega
        omega
    refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_range.mpr hsmall,?_⟩
    refine Finset.mem_biUnion.mpr ⟨A.length,Finset.mem_range.mpr (by omega),?_⟩
    exact Finset.mem_image.mpr ⟨A ++ B,ih htail,by rw [splice,List.take_left,List.drop_left]⟩

def codeFactor : Nat → Nat
  | 0 => 1
  | f+1 => 1 + (f+1) * codeFactor f

theorem radius_pos (hC : 0 < C) (k : Nat) : 0 < radius C k := Nat.pow_pos hC

theorem radius_ge (hC : 0 < C) (k : Nat) : C ≤ radius C k := by
  simpa only [Nat.pow_one,radius] using Nat.pow_le_pow_right hC (show 1 ≤ 2 ^ k from Nat.pow_pos (by decide))

theorem radius_succ (C f : Nat) : radius C (f+1) = radius C f * radius C f := by
  unfold radius
  rw [Nat.pow_succ 2 f,Nat.mul_two,Nat.pow_add]

theorem codes_bound (hC : 0 < C) (f : Nat) :
    C * (codes C f).card ≤ codeFactor f * radius C f := by
  induction f with
  | zero => simp [codes,codeFactor,radius]
  | succ f ih =>
    have hcount : (codes C (f+1)).card ≤ 1 + radius C f * ((f+1) * (codes C f).card) := by
      rw [codes,Nat.add_comm 1 (radius C f * _)]
      apply (Finset.card_insert_le _ _).trans
      apply Nat.add_le_add_right
      refine (Finset.card_biUnion_le_card_mul _ _ ((f+1) * (codes C f).card) ?_).trans ?_
      · intro a _
        refine (Finset.card_biUnion_le_card_mul _ _ (codes C f).card
          (fun _ _ => Finset.card_image_le)).trans ?_
        rw [Finset.card_range]
      · rw [Finset.card_range]
    calc
      _ ≤ C * (1 + radius C f * ((f+1) * (codes C f).card)) :=
        Nat.mul_le_mul_left _ hcount
      _ = C + radius C f * ((f+1) * (C * (codes C f).card)) := by
        rw [Nat.mul_add,Nat.mul_one]
        ac_rfl
      _ ≤ radius C (f+1) + radius C f * ((f+1) * (codeFactor f * radius C f)) :=
        Nat.add_le_add (radius_ge hC _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih))
      _ = _ := by
        rw [codeFactor,Nat.add_mul 1 ((f+1) * codeFactor f),Nat.one_mul,radius_succ]
        ac_rfl

section Covering

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def covered (witness : V → Finset V) (B S : Finset V) : Finset V :=
  B.filter (fun b => ∃ z ∈ S, z ∈ witness b)

private theorem gain [Nonempty V] (witness : V → Finset V) (B : Finset V)
    (hw : ∀ b ∈ B, L ≤ (witness b).card) :
    ∃ z, B.card * L ≤ Fintype.card V * (B.filter (fun b => z ∈ witness b)).card := by
  let gainAt (z : V) := (B.filter (fun b => z ∈ witness b)).card
  obtain ⟨z,_,hz⟩ := Finset.univ.exists_max_image gainAt Finset.univ_nonempty
  refine ⟨z,?_⟩
  calc
    B.card * L = ∑ _b ∈ B, L := by simp
    _ ≤ ∑ b ∈ B, (witness b).card := Finset.sum_le_sum hw
    _ = ∑ b ∈ B, ∑ v : V, (if v ∈ witness b then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.card_filter]
      simp
    _ = ∑ v : V, gainAt v := by rw [Finset.sum_comm]; simp only [gainAt,Finset.card_filter]
    _ ≤ ∑ _v : V, gainAt z := Finset.sum_le_sum hz
    _ = _ := by simp [gainAt]

private theorem greedy [Nonempty V] (witness : V → Finset V) (B : Finset V)
    (hw : ∀ b ∈ B, L ≤ (witness b).card) (m : Nat) :
    ∃ S, S.card ≤ m ∧ (B.card ≤ 2 * (covered witness B S).card ∨
      m * (B.card * L) ≤ 2 * (Fintype.card V * (covered witness B S).card)) := by
  induction m with
  | zero => exact ⟨∅,by simp,Or.inr (by simp)⟩
  | succ m ih =>
    obtain ⟨S,hS,hprev⟩ := ih
    let A := covered witness B S
    by_cases hhalf : B.card ≤ 2 * A.card
    · exact ⟨S,by omega,Or.inl hhalf⟩
    have hprev' := hprev.resolve_left hhalf
    have hsub : A ⊆ B := Finset.filter_subset _ _
    have hrem := Finset.card_sdiff_add_card_eq_card hsub
    obtain ⟨z,hz⟩ := gain witness (B \ A) (L := L)
      (fun b hb => hw b (Finset.mem_sdiff.mp hb).1)
    let D := (B \ A).filter (fun b => z ∈ witness b)
    have hD : Disjoint A D := Finset.disjoint_left.mpr
      (fun _ ha hd => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).2 ha)
    have hcov : A ∪ D ⊆ covered witness B (insert z S) := by
      intro b hb
      rcases Finset.mem_union.mp hb with ha | hd
      · obtain ⟨h₁,v,hv,hv'⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨h₁,v,Finset.mem_insert_of_mem hv,hv'⟩
      · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h₁).1,z,Finset.mem_insert_self _ _,h₂⟩
    have hcards := Finset.card_le_card hcov
    rw [Finset.card_union_of_disjoint hD] at hcards
    have hstep : B.card * L ≤ 2 * (Fintype.card V * D.card) := by
      calc
        _ ≤ (2 * (B \ A).card) * L := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((B \ A).card * L) := Nat.mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ hz
    refine ⟨insert z S,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS),Or.inr ?_⟩
    rw [Nat.succ_mul]
    apply (Nat.add_le_add hprev' hstep).trans
    rw [← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcards)

/-- At least half the objects are witnessed by a set costing at most
2n/L vertices. All cardinalities refer to distinct objects. -/
theorem half_cover [Nonempty V] (witness : V → Finset V) (B : Finset V) (hl : 0 < L)
    (hw : ∀ b ∈ B, L ≤ (witness b).card) :
    ∃ S, S.card * L ≤ 2 * Fintype.card V ∧ B.card ≤ 2 * (covered witness B S).card := by
  by_cases hB : B.Nonempty
  · obtain ⟨b,hb⟩ := hB
    let n := Fintype.card V
    have hn : L ≤ n := (hw b hb).trans (Finset.card_le_univ _)
    obtain ⟨S,hS,hcov⟩ := greedy witness B hw (n / L + 1)
    refine ⟨S,?_,?_⟩
    · have hmul := Nat.mul_le_mul_right L hS
      rw [Nat.succ_mul] at hmul
      have := Nat.div_mul_le_self n L
      change S.card * L ≤ 2 * n
      omega
    rcases hcov with h | h
    · exact h
    · have hbudget : n < (n / L + 1) * L := (Nat.div_lt_iff_lt_mul hl).mp (by omega)
      apply Nat.le_of_mul_le_mul_left _ (Nat.lt_of_lt_of_le hl hn)
      calc
        _ ≤ (n / L + 1) * L * B.card := Nat.mul_le_mul_right _ hbudget.le
        _ = (n / L + 1) * (B.card * L) := by ac_rfl
        _ ≤ 2 * (n * (covered witness B S).card) := h
        _ = _ := by ac_rfl
  · exact ⟨∅,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp hB]⟩

end Covering

end RestorableShortestPaths.Counting
