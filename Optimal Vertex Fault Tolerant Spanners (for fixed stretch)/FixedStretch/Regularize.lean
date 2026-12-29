import FixedStretch.WalkBound

namespace FixedStretch.Reg
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Keep the b heaviest vertices, with ties arbitrary. -/
theorem top_mass (U : Finset V) (b : ℕ) (hb : b ≤ U.card) (d : V → ℕ) :
    ∃ T ⊆ U, T.card = b ∧ b*∑ x ∈ U, d x ≤ U.card*∑ x ∈ T, d x := by
  obtain ⟨T,hT,hmax⟩ := exists_max_image (U.powersetCard b)
    (fun T => ∑ x ∈ T, d x) (powersetCard_nonempty.mpr hb)
  obtain ⟨ht,he⟩ := mem_powersetCard.mp hT
  refine ⟨T,ht,he,?_⟩
  have hs : ∀ x ∈ U \ T, b*d x ≤ ∑ y ∈ T, d y := by
    intro x hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    have h : ∀ y ∈ T, d x ≤ d y := by
      intro y hy
      have hx' : x ∉ T.erase y := fun h => hn (mem_of_mem_erase h)
      have ha : insert x (T.erase y) ∈ U.powersetCard b :=
        mem_powersetCard.mpr ⟨insert_subset hu ((erase_subset _ _).trans ht),by
          rw [card_insert_of_notMem hx',card_erase_of_mem hy,he]
          have := one_le_card.mpr (show T.Nonempty from ⟨y,hy⟩)
          omega⟩
      have hh := hmax _ ha
      rw [sum_insert hx'] at hh
      have := sum_erase_add T d hy
      omega
    simpa [he] using sum_le_sum (s := T) h
  have h := sum_le_sum (s := U \ T) hs
  rw [← mul_sum,sum_const,smul_eq_mul] at h
  have he' : U.card = (U \ T).card + b := by rw [← he,card_sdiff_add_card_eq_card ht]
  rw [← sum_sdiff ht,he',add_mul,mul_add]
  exact Nat.add_le_add_right h _

variable (G : SimpleGraph V)
noncomputable def wt (U : Finset V) (x : V) : ℕ := ∑ y ∈ U, if G.Adj x y then 1 else 0
noncomputable def edges (U : Finset V) : ℕ := (G.induce (↑U : Set V)).edgeFinset.card

omit [Fintype V] [DecidableEq V] in
theorem degree_induced (U : Finset V) (x : U) :
    (G.induce (↑U : Set V)).degree x = wt G U x := by
  rw [← card_neighborFinset_eq_degree]
  let H := G.induce (↑U : Set V)
  have he : H.neighborFinset x = univ.filter (fun y : U => G.Adj x.val y.val) := by
    ext y
    simp [H]
  unfold wt
  rw [he]
  refine (card_filter (fun y : U => G.Adj x.val y.val) univ).trans ?_
  exact sum_finset_coe (fun y => if G.Adj x.val y then (1:ℕ) else 0) U

omit [Fintype V] [DecidableEq V] in
theorem handshake (U : Finset V) : (∑ x ∈ U, wt G U x) = 2*edges G U := by
  unfold edges
  rw [← sum_degrees_eq_twice_card_edges,← sum_finset_coe]
  exact sum_congr rfl (fun x _ => (degree_induced G U x).symm)

omit [Fintype V] [DecidableEq V] in
theorem transpose (U B : Finset V) :
    (∑ x ∈ U, wt G B x) = ∑ x ∈ B, wt G U x := by
  unfold wt
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm y x]

omit [Fintype V] [DecidableEq V] in
theorem wt_mono {U T : Finset V} (ht : T ⊆ U) (x : V) : wt G T x ≤ wt G U x :=
  sum_le_sum_of_subset ht

omit [Fintype V] in
theorem low_edges (U B : Finset V) (hb : B ⊆ U)
    (hl : 2*(∑ x ∈ B, wt G U x) ≤ edges G U) :
    edges G U ≤ 2*edges G (U \ B) := by
  have he : ∀ x, wt G U x = wt G (U \ B) x + wt G B x := by
    intro x
    exact (sum_sdiff hb).symm
  have hh := handshake G U
  rw [← sum_sdiff hb] at hh
  have ht : (∑ x ∈ U \ B, wt G U x) =
      2*edges G (U \ B) + ∑ x ∈ B, wt G (U \ B) x := by
    simp_rw [he,sum_add_distrib,handshake,transpose G (U \ B) B]
  have hle := sum_le_sum (s := B) (fun x _ => wt_mono G (sdiff_subset (s := U) (t := B)) x)
  omega

omit [Fintype V] in
theorem dense_piece (U B : Finset V) (hb : B ⊆ U)
    (hh : edges G U < 2 * ∑ x ∈ B, wt G U x) :
    ∃ W ⊆ U, W.Nonempty ∧ W.card ≤ 2*B.card ∧
      edges G U * W.card ≤ 8 * U.card * edges G W := by
  obtain ⟨T,ht,he,hm⟩ := top_mass U B.card (card_le_card hb) (wt G B)
  rw [transpose] at hm
  have hne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hh
    simp at hh
  let W := T ∪ B
  have hw : W.card ≤ 2*B.card := by
    apply (card_union_le _ _).trans
    omega
  have hu : (∑ x ∈ T, wt G B x) ≤ 2*edges G W := by
    rw [← handshake]
    exact (sum_le_sum (fun x _ => wt_mono G (subset_union_right (s₁ := T) (s₂ := B)) x)).trans
      (sum_le_sum_of_subset subset_union_left)
  refine ⟨W,union_subset ht hb,hne.mono subset_union_right,hw,?_⟩
  nlinarith [Nat.mul_le_mul_left B.card hh.le,Nat.mul_le_mul_left (edges G U) hw,
    Nat.mul_le_mul_left U.card hu]

def Regular (S : Finset V) (R : ℕ) : Prop :=
  ∃ D : ℕ, ∀ x : S, D ≤ (G.induce (↑S : Set V)).degree x ∧
    (G.induce (↑S : Set V)).degree x ≤ R*D

theorem prune (U A : Finset V) (ha : A ⊆ U) (hn : U.Nonempty)
    (hm : 0 < edges G U) (L : ℕ)
    (hl : edges G U ≤ 2*edges G A)
    (hu : ∀ x ∈ A, U.card * wt G U x ≤ L*edges G U) :
    ∃ S ⊆ U, S.Nonempty ∧ edges G U ≤ 4*edges G S ∧ Regular G S (4*L) := by
  let P (S : Finset V) := edges G U*(U.card + S.card) ≤ 4 * U.card * edges G S
  have hn' : 0 < U.card := card_pos.mpr hn
  have hA : P A := by
    unfold P
    nlinarith [Nat.mul_le_mul_left (edges G U) (card_le_card ha),Nat.mul_le_mul_left U.card hl]
  obtain ⟨S,hs,hmin⟩ := exists_min_image (A.powerset.filter P) Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hA⟩⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  have hsa := mem_powerset.mp hs
  have hmass : edges G U ≤ 4*edges G S := by
    apply Nat.le_of_mul_le_mul_left _ hn'
    unfold P at hp
    nlinarith
  have hne : S.Nonempty := by
    by_contra h
    have hh := handshake G S
    rw [not_nonempty_iff_eq_empty.mp h] at hh hmass
    simp at hh
    omega
  let D := (edges G U-1)/(4*U.card) + 1
  have hD : edges G U ≤ 4*U.card*D := by
    have h := Nat.lt_mul_div_succ (edges G U-1) (show 0 < 4*U.card by omega)
    unfold D
    rw [Nat.mul_comm 4 U.card] at *
    omega
  refine ⟨S,hsa.trans ha,hne,hmass,D,?_⟩
  intro x
  constructor
  · have hnot : ¬ P (S.erase x.val) := by
      intro h
      have hi := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsa),h⟩)
      rw [card_erase_of_mem x.property] at hi
      have := card_pos.mpr hne
      omega
    have he := induced_erase_edge_count G S x
    have hdeg := (G.induce (↑S : Set V)).degree_le_card_edgeFinset x
    have hsum : edges G (S.erase x.val) + (G.induce (↑S : Set V)).degree x = edges G S :=
      by unfold edges; rw [he,Nat.sub_add_cancel hdeg]
    have hsize : (S.erase x.val).card + 1 = S.card := by
      rw [card_erase_of_mem x.property]; have := card_pos.mpr hne; omega
    unfold P at hnot hp
    push Not at hnot
    have hh : edges G U < 4*U.card*(G.induce (↑S : Set V)).degree x := by
      nlinarith [congrArg (4*U.card * ·) hsum,congrArg (edges G U * ·) hsize]
    apply Nat.succ_le_of_lt
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
  · rw [degree_induced]
    apply Nat.le_of_mul_le_mul_left _ hn'
    have h := (Nat.mul_le_mul_left U.card (wt_mono G (hsa.trans ha) x.val)).trans
      (hu _ (hsa x.property))
    exact h.trans ((Nat.mul_le_mul_left L hD).trans (le_of_eq (by ring)))

noncomputable def heavy (U : Finset V) (L : ℕ) :=
  U.filter (fun x => L*edges G U < U.card*wt G U x)

omit [Fintype V] [DecidableEq V] in
theorem heavy_small (U : Finset V) (hm : 0 < edges G U) (L : ℕ) :
    L * (heavy G U L).card ≤ 2 * U.card := by
  let B := heavy G U L
  have hh : ∑ _ ∈ B, L * edges G U ≤ ∑ x ∈ B, U.card * wt G U x :=
    sum_le_sum (fun _ h => (mem_filter.mp h).2.le)
  rw [sum_const,smul_eq_mul,← mul_sum] at hh
  have hu : (∑ x ∈ B, wt G U x) ≤ 2 * edges G U := by
    rw [← handshake]
    exact sum_le_sum_of_subset (filter_subset _ _)
  change L * B.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ hm
  nlinarith [Nat.mul_le_mul_left U.card hu]

theorem shrink (m n m' n' r : ℕ) (hs : 8^r * n' ≤ n) (hd : m*n' ≤ 8*n*m') :
    m^r * n'^(r+1) ≤ m'^r * n^(r+1) := by
  calc
    _ = (m*n')^r * n' := by rw [mul_pow,pow_succ n']; ring
    _ ≤ (8*n*m')^r * n' := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
    _ = m'^r*n^r * (8^r*n') := by simp only [mul_pow]; ring
    _ ≤ m'^r*n^r*n := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [pow_succ n]; ring

theorem ratio_trans (m n a b x y r : ℕ) (hb : 0 < b)
    (h1 : m^r*b^(r+1) ≤ a^r*n^(r+1))
    (h2 : a^r*y^(r+1) ≤ x^r*b^(r+1)) :
    m^r*y^(r+1) ≤ x^r*n^(r+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^(r+1) by positivity)
  calc
    _ = m^r*b^(r+1)*y^(r+1) := by ring
    _ ≤ a^r*n^(r+1)*y^(r+1) := Nat.mul_le_mul_right _ h1
    _ = a^r*y^(r+1)*n^(r+1) := by ring
    _ ≤ x^r*b^(r+1)*n^(r+1) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

def ratio (r : ℕ) := 4*(4*8^r)

/-- Appendix A. Recurse on the high vertices and an equally large set
with greatest mass into them. Otherwise prune the low degree side.
Use a stronger potential exponent r = 2k to preserve the order guarantee. -/
theorem regularize (r : ℕ) (hr : 1 ≤ r) (U : Finset V) (hn : U.Nonempty)
    (hm : 0 < edges G U) :
    ∃ S ⊆ U, S.Nonempty ∧ Regular G S (ratio r) ∧
      edges G U ^ r * S.card^(r+1) ≤ (4*edges G S)^r * U.card^(r+1) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    let L := 4*8^r
    let B := heavy G U L
    have hb : B ⊆ U := filter_subset _ _
    by_cases h : 2 * ∑ x ∈ B, wt G U x ≤ edges G U
    · have hu : ∀ x ∈ U \ B, U.card * wt G U x ≤ L*edges G U := by
        intro x hx
        obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
        exact le_of_not_gt (fun he => hb (mem_filter.mpr ⟨hx,he⟩))
      obtain ⟨S,hs,hne,he,hreg⟩ := prune G U (U \ B) sdiff_subset hn hm L
        (low_edges G U B hb h) hu
      exact ⟨S,hs,hne,hreg,Nat.mul_le_mul (Nat.pow_le_pow_left he _)
        (Nat.pow_le_pow_left (card_le_card hs) _)⟩
    obtain ⟨W,hw,hne,hsize,hd⟩ := dense_piece G U B hb (lt_of_not_ge h)
    have hsmall : 8^r*W.card ≤ U.card := by
      have hh : 4*8^r*B.card ≤ 2*U.card := heavy_small G U hm L
      nlinarith [Nat.mul_le_mul_left (8^r) hsize]
    have hpos := card_pos.mpr hne
    have hlt : W.card < U.card := by
      have h8 : 8 ≤ 8^r := Nat.le_self_pow (by omega) _
      nlinarith [Nat.mul_le_mul_right W.card h8]
    have hpos' : 0 < edges G W := by
      by_contra! hz
      have := Nat.mul_pos hm hpos
      rw [show edges G W = 0 by omega,mul_zero] at hd
      omega
    obtain ⟨S,hs,hs',hreg,hp⟩ := ih W (Finset.ssubset_iff_subset_ne.mpr
      ⟨hw,by rintro rfl; omega⟩) hne hpos'
    exact ⟨S,hs.trans hw,hs',hreg,ratio_trans _ _ _ _ _ _ _ hpos (shrink _ _ _ _ _ hsmall hd) hp⟩

theorem ratio_half (m n x y k : ℕ) (hle : y ≤ n)
    (h : m^(2*k)*y^(2*k+1) ≤ x^(2*k)*n^(2*k+1)) :
    m^k*y^(k+1) ≤ x^k*n^(k+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = m^(2*k)*y^(2*k+1)*y := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ x^(2*k)*n^(2*k+1)*n := Nat.mul_le_mul h hle
    _ = _ := by simp only [mul_pow,← pow_mul]; ring

theorem order_bound (m n x y k : ℕ) (hn : 0 < n) (hy : 0 < y)
    (hm : 4^k*n^(k+1) ≤ m^k) (hx : x ≤ y^2)
    (h : m^(2*k)*y^(2*k+1) ≤ (4*x)^(2*k)*n^(2*k+1)) :
    n ≤ y^(2*k) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^(2*k)*n^(2*k+1)*y^(2*k+1) by positivity)
  calc
    _ = (4^k*n^(k+1))^2 * y^(2*k+1) := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ (m^k)^2 * y^(2*k+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
    _ = m^(2*k)*y^(2*k+1) := by rw [← pow_mul,mul_comm k 2]
    _ ≤ _ := h
    _ ≤ (4*y^2)^(2*k)*n^(2*k+1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hx) _)
    _ ≤ (4*y^2)^(2*k)*n^(2*k+1)*y := Nat.le_mul_of_pos_right _ hy
    _ = _ := by simp only [mul_pow,← pow_mul]; ring

omit [DecidableEq V] in
theorem edges_univ : edges G univ = G.edgeFinset.card := by
  have h := handshake G univ
  have hd : ∀ x, wt G univ x = G.degree x := by
    intro x
    rw [← G.card_neighborFinset_eq_degree]
    unfold wt
    rw [← card_filter]
    congr 1
    ext y
    simp
  simp_rw [hd,G.sum_degrees_eq_twice_card_edges] at h
  omega

theorem lemma5 (k : ℕ) (hk : 1 ≤ k) (hn : 0 < Fintype.card V)
    (hm : 4^k*(Fintype.card V)^(k+1) ≤ G.edgeFinset.card^k) :
    ∃ S : Finset V, S.Nonempty ∧ Regular G S (ratio (2*k)) ∧
      Fintype.card V ≤ S.card^(2*k) ∧
      G.edgeFinset.card^k * S.card^(k+1) ≤ (4*edges G S)^k * (Fintype.card V)^(k+1) := by
  have hp : 0 < edges G univ := by
    rw [edges_univ]
    by_contra! hz
    rw [show G.edgeFinset.card = 0 by omega,zero_pow (by omega)] at hm
    exact (not_lt_of_ge hm) (by positivity)
  obtain ⟨S,_,hs,hr,hd⟩ := regularize G (2*k) (by omega) univ
    (card_pos.mp (by simpa using hn)) hp
  rw [edges_univ,card_univ] at hd
  have he : edges G S ≤ S.card^2 := by
    have h := (G.induce (↑S : Set V)).card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right,show Fintype.card (↑S : Set V) = S.card by simp] at h
    exact h.trans ((Nat.div_le_self _ _).trans (by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  exact ⟨S,hs,hr,order_bound _ _ _ _ _ hn (card_pos.mpr hs) hm he hd,
    ratio_half _ _ _ _ _ (card_le_univ S) hd⟩

end FixedStretch.Reg
