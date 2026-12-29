import WeightedAdditive.Endpoints
import WeightedAdditive.Majority
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable {α : Type} {μ : Law α} {O : α → Ed V} {P : Finset (V × V)} {B₀ : ℕ}

def raw (O : α → Ed V) : (k : ℕ) → Draw α k → Ed V
  | 0, _ => ∅
  | k+1, (z,zs) => O z ∪ raw O k zs

theorem Trial.inclusions (h : Trial μ O G P B₀ c) (k : ℕ) (z : Draw α k) :
    run O B₀ k z ⊆ raw O k z ∧ raw O k z ⊆ G.E := by
  induction k with
  | zero => simp [raw,run]
  | succ k ih =>
    obtain ⟨x,xs⟩ := z
    obtain ⟨l,r⟩ := ih xs
    rw [raw,run]
    refine ⟨union_subset_union ?_ l,union_subset (h.sub x) r⟩
    unfold cap
    split <;> simp

theorem Trial.rawMean (h : Trial μ O G P B₀ c) (k : ℕ) :
    (draws μ k).avg (fun z => (#(raw O k z):ℝ)) ≤ k*B₀ := by
  induction k with
  | zero =>
    simp only [raw,card_empty,Nat.cast_zero,Law.const,zero_mul,le_refl]
  | succ k ih =>
    rw [draws,Nat.cast_succ,add_comm (k:ℝ),add_mul,one_mul]
    exact (μ.independent (draws μ k)).union_bound (fun z => O z.1)
      (fun z => raw O k z.2) _ _ ((μ.left _ (fun z => (#(O z):ℝ))).le.trans h.size)
      ((μ.right _ (fun z => (#(raw O k z):ℝ))).le.trans ih)

theorem Trial.rawFailure (h : Trial μ O G P B₀ c) (hb : 0 < B₀) (k : ℕ) :
    (draws μ (98*k)).prob (fun z => ¬Spans G (raw O (98*k) z) P c) ≤
      #P * (1/2:ℝ)^k := by
  apply le_trans _ (h.highProbability hb k)
  apply Law.prob_mono
  intro z bad good
  obtain ⟨inc,sub⟩ := h.inclusions (98*k) z
  exact bad ⟨sub,fun p hp hr => (good.2 p hp hr).mono inc⟩

variable [Fintype V] {q : ℕ}
local notation "n" => Fintype.card V

/-- Keep every output. Coverage has a tail bound, size is controlled in expectation. -/
theorem uncapped11 (G : Graph V) (hn : 0 < n) (hq : 0 < q) (h : n ≤ q^5) (k : ℕ) :
    let μ := (bern V (rate (q^2) n)).independent (bern V (reciprocal (q^2) (Nat.pow_pos hq)))
    ∃ O, Trial μ O G univ (6*n*q^2) (4*G.W) ∧
      (∀ z, raw O (98*k) z ⊆ G.E) ∧
      (draws μ (98*k)).avg (fun z => (#(raw O (98*k) z):ℝ)) ≤ 588*k*n*(q:ℝ)^2 ∧
      (draws μ (98*k)).prob (fun z => ¬ Spans G (raw O (98*k) z) univ (4*G.W))
        ≤ (n:ℝ)^2*(1/2:ℝ)^k := by
  obtain ⟨O,trial⟩ := random11 G hn hq h univ
  refine ⟨O,trial,fun z => (trial.inclusions _ z).2,(trial.rawMean _).trans ?_,
    by simpa [sq] using trial.rawFailure (by positivity) k⟩
  push_cast
  apply le_of_eq
  ring


/-- A separate version with exactly one short geodesic support per ready demand
and none for other demands. T is the sampled tree contribution. -/
theorem direct7 (G : Graph V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^3) :
    ∃ (F : Ed V) (D : V × V → Ed V) (T : Finset V → Ed V),
      Light G F q ∧ #F ≤ n*q ∧ HasTrees G T ∧ (∀ R, #(T R) ≤ #R*n) ∧
      (∀ p, if Ready G F (n/q^2) p then
          ∃ i ≤ n/q^2, ∃ Z, Path G F p.1 p.2 (dist G p.1 p.2) i (D p) Z
        else D p = ∅) ∧
      Trial (bern V (rate q n)) (fun R => F ∪ (P.biUnion D) ∪ T R) G P (3*n*q) (2*G.W) := by
  obtain ⟨F,hl,sf⟩ := init G q
  let L := n/q^2
  let μ := bern V (rate q n)
  have patch (p : V × V) : ∃ D, if Ready G F L p then
      ∃ i ≤ L, ∃ Z, Path G F p.1 p.2 (dist G p.1 p.2) i D Z else D = ∅ := by
    by_cases r : Ready G F L p
    · obtain ⟨i,hi,D,Z,path⟩ := r
      exact ⟨D, by rw [ite_eq_left (show Ready G F L p from ⟨_,hi,_,_,path⟩)]; exact ⟨_,hi,_,path⟩⟩
    exact ⟨∅,by rw [ite_eq_right r]⟩
  choose D buy using patch
  choose T sub sz tr using trees G
  have paid (p : V × V) : D p ⊆ G.E ∧ #(D p \ F) ≤ L := by
    have z := buy p
    split at z
    · obtain ⟨_,hi,_,path⟩ := z
      exact ⟨path.sub,path.cost.trans hi⟩
    simp [z]
  have incl : P.biUnion D ⊆ G.E := biUnion_subset.mpr (fun p _ => (paid p).1)
  refine ⟨F,D,T,hl,sf,tr,sz,buy,fun R => union_subset (union_subset hl.1 incl) (sub R),?_,?_⟩
  · have priceD : #(F ∪ P.biUnion D) ≤ 2*n*q := by
      have h : F ∪ P.biUnion D ⊆ F ∪ P.biUnion (fun p => D p \ F) := by
        intro e he
        by_cases heF : e ∈ F
        · exact mem_union_left _ heF
        obtain ⟨p,hp,hed⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left heF)
        exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hed,heF⟩⟩)
      have cost : #(P.biUnion (fun p => D p \ F)) ≤ #P*L := card_biUnion_le.trans
        (by simpa using sum_le_card_nsmul P (fun p => #(D p \ F)) L (fun p _ => (paid p).2))
      have b : #P*L ≤ n*q := price (q := q^2) (hp.trans (by apply le_of_eq; ring))
      rw [mul_assoc]
      exact (card_le_card h).trans ((card_union_le ..).trans (by omega))
    have tc : μ.avg (fun R => (#(T R):ℝ)) ≤ (q:ℝ)*n := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (mean_le q hn) (Nat.cast_nonneg _))
      rw [← Law.scale]
      exact μ.mono (fun R => by exact_mod_cast sz R)
    apply (μ.union_bound (fun _ => F ∪ P.biUnion D) T _ _ ((μ.const _).le) tc).trans
    have t := Nat.cast_le (α := ℝ) |>.mpr priceD
    push_cast at t ⊢
    linarith
  intro p hp
  by_cases ready : Ready G F L p
  · have h := buy p
    rw [ite_eq_left ready] at h
    obtain ⟨_,_,_,path⟩ := h
    apply le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    intro R _
    have s : D p ⊆ F ∪ P.biUnion D ∪ T R :=
      (subset_biUnion_of_mem D hp).trans (subset_union_right.trans subset_union_left)
    exact (path.use s).weaken (by linarith [G.nonneg])
  by_cases reach : Reach G p.1 p.2
  swap
  · refine le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact fun _ hr => (reach hr).elim
  obtain ⟨i,A,Z,path⟩ := geodesic F reach
  have hi : L+1 ≤ i := Nat.lt_of_not_ge (fun hi => ready ⟨_,hi,_,_,path⟩)
  have cnt := (Nat.mul_le_mul_right q hi).trans (theorem5 hl path (tight_dist G _ _))
  have s := scale (m := n) (q := q^2) (k := q) (d := q) (by positivity) (by ring)
  have hit := scaledHit hn s (around F Z) (cnt.trans (by omega))
  apply le_trans (by norm_num : (1:ℝ)/49 ≤ 1/7) ((good_hit _ hit).trans ?_)
  apply Law.prob_mono
  intro R h
  obtain ⟨r,hr,he⟩ := not_disjoint_iff.mp h
  obtain ⟨v,hv,e⟩ := mem_around.mp he
  exact fun _ => (viaTree (tr R r hr) path hv (hl.1 e)).mono subset_union_right

end WA
