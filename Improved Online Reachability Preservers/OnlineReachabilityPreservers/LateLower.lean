import OnlineReachabilityPreservers.LocalBranching

/-! A directed version of the Lemma 26 count. Require the first path
to be later than the middle path, and the last path to be earlier.
Only the first endpoint needs an extra restriction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset
variable {V I : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]
variable {K : Type*} [LinearOrder K]

def after (paths : I → Finset V) (v : V) (i : I) :=
  (occurrences paths v).filter (i < ·)

def rich (paths : I → Finset V) (d : ℕ) (i : I) : Finset V :=
  (paths i).filter (fun v => d ≤ (after paths v i).card)

private def earlierVertices (s : Finset V) (position : V → K) (y : V) : Finset V :=
  s.filter fun x => position x < position y

private def goodVertices (paths : I → Finset V) (position : I → V → K) (d ℓ : ℕ) (i : I) : Finset V :=
  (rich paths d i).filter fun y => ℓ ≤ (earlierVertices (rich paths d i) (position i) y).card

omit [Fintype V] [LinearOrder V] in
theorem early_count (s : Finset V) (position : V → K) (unique : Set.InjOn position s) (ℓ : ℕ) :
    (s.filter fun y => ¬ ℓ ≤ (earlierVertices s position y).card).card ≤ ℓ := by
  have increase {x y : V} (hx : x ∈ s) (advance : position x < position y) :
      (earlierVertices s position x).card < (earlierVertices s position y).card := by
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.trans advance⟩, ?_⟩
    intro equal
    have hx' : x ∈ earlierVertices s position y := mem_filter.mpr ⟨hx, advance⟩
    rw [← equal] at hx'
    exact (lt_irrefl _) (mem_filter.mp hx').2
  calc
    _ ≤ (range ℓ).card := by
      apply card_le_card_of_injOn (fun y => (earlierVertices s position y).card)
      · intro y hy
        exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hy).2)
      · intro x hx y hy eq
        obtain ⟨hx, _⟩ := mem_filter.mp hx
        obtain ⟨hy, _⟩ := mem_filter.mp hy
        rcases lt_trichotomy (position x) (position y) with earlier | same | later
        · exact ((increase hx earlier).ne eq).elim
        · exact unique hx hy same
        · exact ((increase hy later).ne' eq).elim
    _ = _ := card_range ℓ

theorem rich_sum (paths : I → Finset V) (d : ℕ) :
    (∑ i, (paths i).card) ≤ (∑ i, (rich paths d i).card) + Fintype.card V * d := by
  rw [← sum_occurrences paths, ← sum_occurrences (rich paths d),
    ← show (∑ _ : V, d) = Fintype.card V * d by simp, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  let s := occurrences paths v
  have small := early_count s (fun i => OrderDual.toDual i)
    (fun _ _ _ _ eq => OrderDual.toDual.injective eq) d
  have sub : s.filter (fun i => d ≤ (after paths v i).card) ⊆ occurrences (rich paths d) v := by
    intro i hi
    obtain ⟨m,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨(mem_filter.mp m).2,b⟩⟩
  exact (card_filter_add_card_filter_not (s := s) (fun i => d ≤ (after paths v i).card)).symm.le.trans
    (Nat.add_le_add (card_le_card sub) small)

omit [Fintype V] in
private theorem goodVertices_sum (paths : I → Finset V) (position : I → V → K)
    (unique : ∀ i, Set.InjOn (position i) (paths i)) (d ℓ : ℕ) :
    (∑ i, (rich paths d i).card) ≤
      (∑ i, (goodVertices paths position d ℓ i).card) + Fintype.card I * ℓ := by
  rw [← show (∑ _ : I, ℓ) = Fintype.card I * ℓ by simp, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let s := rich paths d i
  have eq := card_filter_add_card_filter_not (s := s) (fun y => ℓ ≤ (earlierVertices s (position i) y).card)
  change s.card ≤ (goodVertices paths position d ℓ i).card + ℓ
  rw [← eq]
  exact Nat.add_le_add_left (early_count s (position i) ((unique i).mono (filter_subset _ _)) ℓ) _

/-- Every good collision extends at each high-degree predecessor to a distinct counted chain. -/
private theorem extend_collisions (paths : I → Finset V) (position : I → V → K)
    (chains : Finset ((I × I) × (I × V × V)))
    (accept : ∀ {l m r x y}, m < l → r < m → x ∈ paths l → y ∈ paths r →
      x ∈ paths m → y ∈ paths m → position m x < position m y → ((l, r), m, x, y) ∈ chains)
    (d ℓ : ℕ) :
    (collisions (goodVertices paths position d ℓ)).card * (ℓ * d) ≤ chains.card := by
  classical
  let g := collisions (goodVertices paths position d ℓ)
  let prior (w : V × I × I) := earlierVertices (rich paths d w.2.2) (position w.2.2) w.1
  let choices (w : V × I × I) (x : V) := after paths x w.2.2
  let pairs := g.sigma fun w => (prior w).sigma (choices w)
  let witness (w : Σ _ : V × I × I, Σ _ : V, I) : (I × I) × (I × V × V) :=
    ((w.2.2, w.1.2.1), (w.1.2.2, w.2.1, w.1.1))
  have into : pairs.card ≤ chains.card := by
    apply card_le_card_of_injOn witness
    · rintro ⟨⟨y, r, m⟩, x, l⟩ hp
      obtain ⟨hw, hxl⟩ := mem_sigma.mp hp
      have hc : (y, r, m) ∈ collisions (goodVertices paths position d ℓ) := hw
      obtain ⟨_, hrm, hyr, hym⟩ := mem_filter.mp hc
      obtain ⟨hx, hl⟩ := mem_sigma.mp hxl
      have hx' : x ∈ earlierVertices (rich paths d m) (position m) y := hx
      have hl' : l ∈ after paths x m := hl
      exact accept (mem_filter.mp hl').2 hrm (mem_filter.mp (mem_filter.mp hl').1).2
        (mem_filter.mp (mem_filter.mp hyr).1).1
        (mem_filter.mp (mem_filter.mp hx').1).1
        (mem_filter.mp (mem_filter.mp hym).1).1 (mem_filter.mp hx').2
    · rintro ⟨⟨y, r, m⟩, x, l⟩ _ ⟨⟨y', r', m'⟩, x', l'⟩ _ he
      change ((l, r), m, x, y) = ((l', r'), m', x', y') at he
      cases he
      rfl
  refine le_trans ?_ into
  rw [card_sigma]
  calc
    _ = ∑ w ∈ g, ℓ * d := by simp [g]
    _ ≤ _ := by
      apply sum_le_sum
      intro w hw
      have hg : w ∈ collisions (goodVertices paths position d ℓ) := hw
      have hℓ : ℓ ≤ (prior w).card := (mem_filter.mp (mem_filter.mp hg).2.2.2).2
      rw [card_sigma]
      calc
        _ ≤ (prior w).card * d := Nat.mul_le_mul_right _ hℓ
        _ = ∑ x ∈ prior w, d := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx
          have hprior : x ∈ earlierVertices (rich paths d w.2.2) (position w.2.2) w.1 := hx
          have hd := (mem_filter.mp (mem_filter.mp hprior).1).2
          exact hd

private theorem cut_budget {m n : ℕ} (hn : 0 < n) (hm : 4 * n ≤ m) :
    0 < m / (4 * n) ∧ m ≤ 8 * n * (m / (4 * n)) := by
  have h4 : 0 < 4 * n := by omega
  have hd := Nat.div_pos hm h4
  have h := Nat.lt_mul_div_succ m h4
  refine ⟨hd, ?_⟩
  have hnext : m / (4 * n) + 1 ≤ 2 * (m / (4 * n)) := by omega
  exact h.le.trans ((Nat.mul_le_mul_left (4 * n) hnext).trans (by ring_nf; rfl))

/-- A finite version of the Appendix A lower count, obtained by thresholding incidences.
This avoids assuming a split or cleaning operation preserves the bridge condition. -/
theorem ranked (paths : I → Finset V) (position : I → V → K)
    (unique : ∀ i, Set.InjOn (position i) (paths i))
    (chains : Finset ((I × I) × (I × V × V)))
    (accept : ∀ {l m r x y}, m < l → r < m → x ∈ paths l → y ∈ paths r →
      x ∈ paths m → y ∈ paths m → position m x < position m y → ((l, r), m, x, y) ∈ chains)
    (hn : 0 < Fintype.card V) (hp : 0 < Fintype.card I)
    (hdense : 16 * Fintype.card V ≤ ∑ i, (paths i).card)
    (hlong : 8 * Fintype.card I ≤ ∑ i, (paths i).card) :
    (∑ i, (paths i).card)^4 ≤ 2048 * (Fintype.card V)^2 * Fintype.card I *
      chains.card := by
  let n := Fintype.card V
  let p := Fintype.card I
  let m := ∑ i, (paths i).card
  let d := m / (4 * n)
  let ℓ := m / (4 * p)
  let G := ∑ i, (goodVertices paths position d ℓ i).card
  let Q := (collisions (goodVertices paths position d ℓ)).card
  have hclean := rich_sum paths d
  have hgood := goodVertices_sum paths position unique d ℓ
  change m ≤ (∑ i, (rich paths d i).card) + n*d at hclean
  change (∑ i, (rich paths d i).card) ≤ G + p*ℓ at hgood
  have hdn : 4 * (n * d) ≤ m := by
    have h := Nat.div_mul_le_self m (4*n)
    convert h using 1
    ring
  have hlp : 4 * (p * ℓ) ≤ m := by
    have h := Nat.div_mul_le_self m (4*p)
    convert h using 1
    ring
  have hmG : m ≤ 2 * G := by omega
  have hlong' : 8*p ≤ m := hlong
  have hdense' : 16*n ≤ m := hdense
  have hGn : 2*n ≤ G := by omega
  have hCS : G^2 ≤ n * (G + 2*Q) := incidence_square (goodVertices paths position d ℓ) Q le_rfl
  have hGQ : G^2 ≤ 4*n*Q := by
    have h := Nat.mul_le_mul_right G hGn
    nlinarith only [h, hCS]
  have hMQ : m^2 ≤ 16*n*Q := by
    have h := Nat.pow_le_pow_left hmG 2
    nlinarith only [h, hGQ]
  have hmd := (cut_budget hn (show 4*n ≤ m by omega)).2
  have hmℓ := (cut_budget hp (show 4*p ≤ m by omega)).2
  have hmD : m ≤ 16*n*d := hmd.trans (Nat.mul_le_mul_right d (by omega))
  have hcount : Q * (ℓ * d) ≤ chains.card := extend_collisions paths position chains (fun a b c d e f g => accept a b c d e f g) d ℓ
  change m^4 ≤ 2048 * n^2 * p * chains.card
  calc
    m^4 = m^2 * m * m := by ring
    _ ≤ (16*n*Q) * (8*p*ℓ) * (16*n*d) := by gcongr
    _ = (2048*n^2*p) * (Q * (ℓ * d)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcount

noncomputable def chains (paths : I → List V) :=
  (listRChains paths).filter fun w => w.2.1 < w.1.1

theorem lower (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (hn : 0 < Fintype.card V) (hp : 0 < Fintype.card I)
    (hdense : 16 * Fintype.card V ≤ ∑ i, (paths i).length)
    (hlong : 8 * Fintype.card I ≤ ∑ i, (paths i).length) :
    (∑ i, (paths i).length)^4 ≤ 2048 * (Fintype.card V)^2 * Fintype.card I * (chains paths).card := by
  let marks (i : I) := (paths i).toFinset
  let position (i : I) (v : V) := (paths i).idxOf v
  have length (i : I) : (marks i).card = (paths i).length := List.toFinset_card_of_nodup (simple i)
  have injective (i : I) : Set.InjOn (position i) (marks i) := by
    intro x hx y _ equal
    exact (List.idxOf_inj (List.mem_toFinset.mp hx)).mp equal
  have lower := ranked marks position injective (chains paths)
    (fun late earlier left right mx my order => mem_filter.mpr ⟨mem_listRChains.mpr
      ⟨late.ne', (earlier.trans late).ne', earlier, List.mem_toFinset.mp left, List.mem_toFinset.mp right,
        List.mem_toFinset.mp mx, List.mem_toFinset.mp my, order⟩,late⟩)
    hn hp (by simpa only [length] using hdense) (by simpa only [length] using hlong)
  simpa only [length] using lower

end OnlineReachabilityPreservers.Late
