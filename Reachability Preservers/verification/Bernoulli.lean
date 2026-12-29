import ReachabilityPreservers

/- Section 2.2 of arXiv 1710.11250v3. Independent inclusion at rate q = 1/ℓ. -/
namespace ReachabilityPreservers.Bernoulli
open Finset
noncomputable section
variable {V K : Type*} [DecidableEq V] [Fintype V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : K}

def mass (q : K) (R : Finset V) := (∏ _ ∈ R, q) * ∏ _ ∈ Rᶜ, (1-q)
def mean (q : K) (X : Finset V → K) := ∑ R, mass q R * X R

theorem nonneg (a : 0 ≤ q) (b : q ≤ 1) (R : Finset V) : 0 ≤ mass q R :=
  mul_nonneg (prod_nonneg fun _ _ => a) (prod_nonneg fun _ _ => sub_nonneg.mpr b)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem total (q : K) : (∑ R : Finset V, mass q R) = 1 := by
  unfold mass
  rw [← Fintype.prod_add]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem fixed (q c : K) : mean q (fun _ : Finset V => c) = c := by
  rw [mean,← sum_mul,total,one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem average_add (q : K) (X Y : Finset V → K) :
    mean q (fun R => X R + Y R) = mean q X + mean q Y := by
  simp only [mean,mul_add,sum_add_distrib]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem scale (q c : K) (X : Finset V → K) :
    mean q (fun R => c * X R) = c * mean q X := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem swap {ι : Type*} (q : K) (P : Finset ι) (X : ι → Finset V → K) :
    mean q (fun R => ∑ i ∈ P, X i R) = ∑ i ∈ P, mean q (X i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem mono (a : 0 ≤ q) (b : q ≤ 1) {X Y : Finset V → K} (h : ∀ R, X R ≤ Y R) :
    mean q X ≤ mean q Y :=
  sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h R) (nonneg a b R)

def miss (T R : Finset V) : K := if Disjoint R T then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem miss_probability (q : K) (T : Finset V) :
    mean q (miss T) = (1-q)^T.card := by
  let f := fun v => if v ∈ T then (0 : K) else q
  calc
    _ = ∑ R : Finset V, (∏ v ∈ R, f v) * ∏ _ ∈ Rᶜ, (1-q) := by
      refine sum_congr rfl fun R _ => ?_
      by_cases h : Disjoint R T
      · have e : (∏ v ∈ R, f v) = ∏ _ ∈ R, q :=
          prod_congr rfl fun v hv => ite_eq_right (disjoint_left.mp h hv)
        simp only [mass,miss,h,ite_true,mul_one,e]
      · obtain ⟨v,r,t⟩ := not_disjoint_iff.mp h
        have z : (∏ v ∈ R, f v) = 0 := prod_eq_zero r (ite_eq_left t)
        simp [miss,h,z]
    _ = ∏ v : V, if v ∈ T then 1-q else 1 := by
      rw [← Fintype.prod_add]
      refine prod_congr rfl fun v _ => ?_
      by_cases e : v ∈ T <;> simp [f,e]
    _ = _ := by rw [prod_ite_mem univ T (fun _ => 1-q),univ_inter,prod_const]

theorem size (q : K) : mean q (fun R : Finset V => (R.card : K)) = (Fintype.card V : K)*q := by
  let X := fun v : V => fun R : Finset V => if v ∈ R then (1 : K) else 0
  have each (v : V) : mean q (X v) = q := by
    have e : (fun R => X v R + miss {v} R) = (fun _ => (1 : K)) := by
      funext R
      by_cases h : v ∈ R <;> simp [X,miss,h]
    have m := average_add q (X v) (miss {v})
    rw [e,fixed,miss_probability,card_singleton,pow_one] at m
    linarith
  have e (R : Finset V) : (R.card : K) = ∑ v, X v R := by
    simp [X]
  simp_rw [e]
  rw [swap]
  simp [each]

theorem decay (_a : 0 ≤ q) (b : q ≤ 1) (d : ℕ) :
    (1 + d*q)*(1-q)^d ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ,mul_comm ((1-q)^d),← mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr b) d)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := K) d) (sq_nonneg q)]

theorem missed_cost (a : 0 ≤ q) (b : q ≤ 1) (T : Finset V) :
    q * mean q (fun R => (T.card : K) * miss T R) ≤ 1 := by
  rw [scale,miss_probability]
  have z := pow_nonneg (sub_nonneg.mpr b) T.card
  linarith [decay a b T.card]

theorem jensen (a : 0 ≤ q) (b : q ≤ 1) (X : Finset V → K) :
    mean q X ^ 2 ≤ mean q (fun R => X R ^ 2) := by
  have t : mean q (fun R => 2 * mean q X * X R) ≤
      mean q (fun R => X R ^ 2 + mean q X ^ 2) :=
    mono a b fun R => by nlinarith [sq_nonneg (X R - mean q X)]
  rw [scale,average_add,fixed] at t
  linarith

/-- A simple path, indexed by its exact sets of vertices and arcs. -/
inductive Path (G : Graph V) (s : V) : V → Finset V → Graph V → Prop
  | start : Path G s s {s} ∅
  | append {u t : V} {T : Finset V} {E : Graph V} (p : Path G s u T E)
      (e : (u,t) ∈ G) (fresh : t ∉ T) : Path G s t (insert t T) (insert (u,t) E)

variable {G P E : Graph V} {s t : V} {T : Finset V}

omit [Fintype V] in
theorem Path.prefix (h : Path G s t T E) {v : V} (m : v ∈ T) :
    ∃ U A, Path G s v U A := by
  induction h with
  | start => rw [mem_singleton.mp m];exact ⟨_,_,.start⟩
  | append p e f ih =>
    rcases mem_insert.mp m with rfl|r
    · exact ⟨_,_,.append p e f⟩
    · exact ih r

omit [Fintype V] in
theorem exists_path (h : Reach G s t) : ∃ T E, Path G s t T E := by
  induction h with
  | refl => exact ⟨_,_,.start⟩
  | @tail u v _ e ih =>
    obtain ⟨T,E,p⟩ := ih
    by_cases m : v ∈ T
    · exact p.prefix m
    · exact ⟨_,_,.append p e m⟩

omit [Fintype V] in
theorem Path.spec (h : Path G s t T E) :
    E ⊆ G ∧ Reach E s t ∧ E.card+1 = T.card ∧
    (∀ e ∈ E, e.2 ∈ T) ∧ ∀ v ∈ T, Reach G s v ∧ Reach G v t := by
  induction h with
  | start =>
    refine ⟨empty_subset _,.refl,by simp,by simp,fun v m => ?_⟩
    rw [mem_singleton.mp m]
    exact ⟨.refl,.refl⟩
  | @append u v T E p e f ih =>
    obtain ⟨x,y,z,r,a⟩ := ih
    have d : (u,v) ∉ E := fun m => f (r _ m)
    refine ⟨insert_subset e x,(liftReach (subset_insert _ _) y).tail (mem_insert_self _ _),
      by rw [card_insert_of_notMem d,card_insert_of_notMem f,z],?_,?_⟩
    · intro b m
      rcases mem_insert.mp m with rfl|m
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (r _ m)
    · intro w m
      rcases mem_insert.mp m with rfl|m
      · exact ⟨(liftReach x y).tail e,.refl⟩
      · exact ⟨(a _ m).1,(a _ m).2.tail e⟩

/-- Unreachable requests are allowed and incur no path cost. -/
structure Routes (G : Graph V) where
  nodes : V × V → Finset V
  edges : V × V → Graph V
  valid : ∀ p, Path G p.1 p.2 (nodes p) (edges p) ∨
    (¬ Reach G p.1 p.2 ∧ nodes p = ∅ ∧ edges p = ∅)

omit [Fintype V] in
theorem available (G : Graph V) : Nonempty (Routes G) := by
  have h (p : V × V) : ∃ T E, Path G p.1 p.2 T E ∨
      (¬ Reach G p.1 p.2 ∧ T = ∅ ∧ E = ∅) := by
    by_cases a : Reach G p.1 p.2
    · obtain ⟨T,E,h⟩ := exists_path a
      exact ⟨_,_,.inl h⟩
    · exact ⟨_,_,.inr ⟨a,rfl,rfl⟩⟩
  exact ⟨⟨fun p => (h p).choose,fun p => (h p).choose_spec.choose,
    fun p => (h p).choose_spec.choose_spec⟩⟩

variable (D : Routes G) (P : Graph V)
def skipped (R : Finset V) := P.filter fun p => Disjoint R (D.nodes p)
def direct (R : Finset V) := (skipped D P R).biUnion D.edges
def hit (R : Finset V) := P \ skipped D P R
def pivot (R : Finset V) (p : V × V) :=
  if h : (R ∩ D.nodes p).Nonempty then Classical.choose h else p.1
def splitPairs (R : Finset V) (f : V × V → V) :=
  (hit D P R).image fun p => (pivot D R p, f p)

omit [Fintype V] in
theorem pivot_spec (R : Finset V) {p : V × V} (m : p ∈ hit D P R) :
    pivot D R p ∈ R ∩ D.nodes p ∧ Reach G p.1 (pivot D R p) ∧ Reach G (pivot D R p) p.2 := by
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  obtain ⟨w,z,x⟩ := not_disjoint_iff.mp (show ¬Disjoint R (D.nodes p) from
    fun b => v (mem_filter.mpr ⟨u,b⟩))
  have ne : (R ∩ D.nodes p).Nonempty := ⟨w,mem_inter.mpr ⟨z,x⟩⟩
  have r : pivot D R p ∈ R ∩ D.nodes p := by
    rw [pivot,dite_eq_left ne]
    exact Classical.choose_spec ne
  rcases D.valid p with h|h
  · exact ⟨r,h.spec.2.2.2.2 _ (mem_inter.mp r).2⟩
  · simp [h.2.1] at x

def charge (P : Graph V) (R : Finset V) :=
  Nat.sqrt (Fintype.card V * (P.card * R.card))

theorem side (H : Graph V) (R : Finset V) (f : V × V → V) :
    ∃ A, Preserves H A (splitPairs D P R f) ∧ A.card ≤ 3*Fintype.card V + charge P R := by
  obtain ⟨A,x,y⟩ := theorem_one H (splitPairs D P R f) R (by
    intro e m
    obtain ⟨p,u,rfl⟩ := mem_image.mp m
    exact (mem_inter.mp (pivot_spec D P R u).1).1)
  have z : (splitPairs D P R f).card ≤ P.card :=
    card_image_le.trans (card_le_card sdiff_subset)
  exact ⟨A,x,y.trans (Nat.add_le_add_left
    (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z))) _)⟩

def halfGraph (H : Graph V) (R : Finset V) (f : V × V → V) :=
  (side D P H R f).choose

def output (R : Finset V) :=
  direct D P R ∪ (rev (halfGraph D P (rev G) R Prod.fst) ∪ halfGraph D P G R Prod.snd)

theorem feasible (R : Finset V) :
    Preserves G (output D P R) P ∧ (output D P R).card ≤
      (direct D P R).card + (6*Fintype.card V + 2*charge P R) := by
  have s (H : Graph V) (f : V × V → V) : Preserves H (halfGraph D P H R f) (splitPairs D P R f) ∧
      (halfGraph D P H R f).card ≤ 3*Fintype.card V + charge P R :=
    (side D P H R f).choose_spec
  obtain ⟨x,u⟩ := s (rev G) Prod.fst
  obtain ⟨y,v⟩ := s G Prod.snd
  refine ⟨⟨union_subset (biUnion_subset.mpr ?_) (union_subset (rev_sub x.1) y.1),?_⟩,?_⟩
  · intro p _
    rcases D.valid p with a|a
    · exact a.spec.1
    · rw [a.2.2];exact empty_subset _
  · intro p m w
    by_cases z : p ∈ skipped D P R
    · rcases D.valid p with a|a
      · exact liftReach (Subset.trans (subset_biUnion_of_mem _ z) subset_union_left) a.spec.2.1
      · exact (a.1 w).elim
    have a : p ∈ hit D P R := mem_sdiff.mpr ⟨m,z⟩
    obtain ⟨_,h,j⟩ := pivot_spec D P R a
    have l := x.2 (pivot D R p,p.1) (mem_image_of_mem _ a) (flipReach h)
    have r := y.2 (pivot D R p,p.2) (mem_image_of_mem _ a) j
    exact liftReach subset_union_right
      ((liftReach subset_union_left (flipReach l)).trans (liftReach subset_union_right r))
  · unfold output
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply (card_union_le _ _).trans
    have a := Nat.add_le_add ((card_image_le (s := halfGraph D P (rev G) R Prod.fst) (f := Prod.swap)).trans u) v
    exact a.trans (by omega)

def pathCost (R : Finset V) : K := ∑ p ∈ P, ((D.edges p).card : K)*miss (D.nodes p) R

omit [Fintype V] in
theorem direct_bound (R : Finset V) : ((direct D P R).card : K) ≤ pathCost D P R := by
  apply (Nat.cast_le.mpr (card_biUnion_le (s := skipped D P R) (t := D.edges))).trans
  simp [skipped,Nat.cast_sum,sum_filter,pathCost,miss,mul_ite]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem exact_missed (q : K) :
    mean q (pathCost D P) = ∑ p ∈ P, ((D.edges p).card : K)*(1-q)^(D.nodes p).card := by
  unfold pathCost
  rw [swap q P (fun p R => ((D.edges p).card : K)*miss (D.nodes p) R)]
  simp_rw [scale,miss_probability]

theorem expected_missed (a : 0 ≤ q) (b : q ≤ 1) :
    q * mean q (fun R => ((direct D P R).card : K)) ≤ P.card := by
  apply (mul_le_mul_of_nonneg_left (mono a b (direct_bound D P)) a).trans
  rw [exact_missed,mul_sum]
  apply (sum_le_sum (g := fun _ => (1 : K)) ?_).trans (by simp)
  intro p _
  have e : (D.edges p).card ≤ (D.nodes p).card := by
    rcases D.valid p with h|h
    · exact (Nat.le_succ _).trans h.spec.2.2.1.le
    · simp [h.2.2]
  have l := missed_cost a b (D.nodes p)
  rw [scale,miss_probability] at l
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (pow_nonneg (sub_nonneg.mpr b) _)) a).trans l

theorem expected_split (a : 0 ≤ q) (b : q ≤ 1) :
    mean q (fun R => (charge P R : K)) ^ 2 ≤ (Fintype.card V : K)^2*P.card*q := by
  apply (jensen a b _).trans
  have h (R : Finset V) : (charge P R : K) ^ 2 ≤
      (Fintype.card V : K) * P.card * R.card := by
    rw [sq,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,mul_assoc (Fintype.card V)]
    exact Nat.cast_le.mpr (Nat.sqrt_le _)
  apply (mono a b h).trans
  rw [scale,size]
  exact le_of_eq (by ring)

def cost (R : Finset V) : K := (output D P R).card

theorem general (a : 0 ≤ q) (b : q ≤ 1) :
    let n : K := Fintype.card V
    let p : K := P.card
    let x := mean q (fun R => (charge P R : K))
    x^2 ≤ n^2*p*q ∧ q*mean q (cost D P) ≤ p + q*(6*n+2*x) := by
  refine ⟨expected_split P a b,?_⟩
  have h (R : Finset V) : cost D P R ≤
      ((direct D P R).card : K) + (6*(Fintype.card V : K) + 2*(charge P R : K)) := by
    have u : ((output D P R).card : K) ≤ ↑((direct D P R).card +
        (6*Fintype.card V+2*charge P R)) := Nat.cast_le.mpr (feasible D P R).2
    push_cast at u
    exact u
  have e := mono a b h
  rw [average_add,average_add,fixed,scale] at e
  apply (mul_le_mul_of_nonneg_left e a).trans
  rw [mul_add]
  exact add_le_add (expected_missed D P a b) le_rfl

theorem attained (a : 0 ≤ q) (b : q ≤ 1) (X : Finset V → K) :
    ∃ R, 0 < mass q R ∧ X R ≤ mean q X := by
  obtain ⟨R,m,r⟩ := exists_lt_of_sum_lt (show (∑ _ : Finset V, (0 : K)) < ∑ R : Finset V, mass q R by rw [total,sum_const_zero];exact zero_lt_one)
  by_contra! h
  have l : mean q (fun _ : Finset V => mean q X) < mean q X := by
    unfold mean
    refine sum_lt_sum ?_ ⟨R,m,mul_lt_mul_of_pos_left (h R r) r⟩
    intro T _
    rcases (nonneg a b T).eq_or_lt with z|z
    · rw [← z,zero_mul,zero_mul]
    · exact (mul_lt_mul_of_pos_left (h T z) z).le
  rw [fixed] at l
  exact lt_irrefl _ l

theorem ratio (a : 0 < q) (b : q ≤ 1) (bal : (Fintype.card V : K)^2*q^3 ≤ P.card) :
    mean q (cost D P) ≤ 6*(Fintype.card V : K)+3*(P.card : K)/q := by
  let n : K := Fintype.card V
  let p : K := P.card
  let x := mean q (fun R => (charge P R : K))
  obtain ⟨u,v⟩ := general D P a.le b
  have w : (q*x)^2 ≤ p^2 := calc
    _ = q^2*x^2 := mul_pow _ _ _
    _ ≤ q^2*(n^2*p*q) := mul_le_mul_of_nonneg_left u (sq_nonneg q)
    _ = n^2*q^3*p := by ring
    _ ≤ p*p := mul_le_mul_of_nonneg_right bal (Nat.cast_nonneg _)
    _ = _ := (sq _).symm
  have y : q*x ≤ p := by
    have hp : 0 ≤ p := Nat.cast_nonneg _
    nlinarith
  apply le_of_mul_le_mul_left _ a
  rw [mul_add,mul_div_cancel₀ _ a.ne']
  change q * mean q (cost D P) ≤ q * (6*n) + 3*p
  change q * mean q (cost D P) ≤ p + q*(6*n+2*x) at v
  linarith

/-- Exact balancing, q cubed times n squared equals p. -/
theorem balanced (a : 0 < q) (b : q ≤ 1) (bal : (Fintype.card V : K)^2*q^3 = P.card) :
    let n : K := Fintype.card V
    let p : K := P.card
    (mean q (cost D P)-6*n)^3 ≤ 27*(n*p)^2 := by
  let n : K := Fintype.card V
  let p : K := P.card
  have h : mean q (cost D P) - 6*n ≤ 3*p/q := by
    exact sub_le_iff_le_add'.mpr (ratio D P a b bal.le)
  have e : (3*p/q)^3 = 27*(n*p)^2 := by
    rw [div_pow,div_eq_iff (pow_ne_zero 3 a.ne')]
    change n^2*q^3 = p at bal

    rw [← bal]
    ring
  by_cases t : 0 ≤ mean q (cost D P) - 6*n
  · exact (pow_le_pow_left₀ t h 3).trans e.le
  have w := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (mean q (cost D P)-6*n)) (le_of_not_ge t)
  change (mean q (cost D P)-6*n)^3 ≤ 27*(n*p)^2
  rw [pow_succ]
  exact w.trans (by positivity)

/-- Rounding in a field that need not have a cube root. -/
theorem rounded (hp : 0 < P.card) (hn : 0 < Fintype.card V) :
    ∃ q : K, 0 < q ∧ q ≤ 1 ∧
      (mean q (cost D P) - 6*(Fintype.card V : K))^3 ≤
        216*((Fintype.card V : K)*P.card)^2 := by
  let n := Fintype.card V
  let p := P.card
  obtain ⟨k,h,l⟩ := cube_bracket (n*p)
  have hk : 0 < k := by
    by_contra! z
    have u := Nat.mul_pos hn hp
    change 0 < n*p at u
    rw [show k=0 by omega] at l
    simp at l
    omega
  have kn : k ≤ n := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le k) (Nat.zero_le n) (by decide : 3 ≠ 0)).mp
    exact h.trans ((Nat.mul_le_mul_left n (Thin.cap P)).trans (le_of_eq (by unfold n;ring)))
  have h' : (k : K)^3 ≤ n*(p : K) := by exact_mod_cast h
  have l' : (n : K)*p ≤ 8*(k : K)^3 := by
    have e : n*p ≤ 8*k^3 := l.le.trans
      ((Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 3).trans (le_of_eq (by ring)))
    exact_mod_cast e
  have np : (0 : K) < n := Nat.cast_pos.mpr hn
  have kp : (0 : K) < k := Nat.cast_pos.mpr hk
  let q := (k : K)/n
  have a : 0 < q := div_pos kp np
  have b : q ≤ 1 := (div_le_one np).mpr (Nat.cast_le.mpr kn)
  have bal : (n : K)^2*q^3 ≤ p := by
    dsimp [q]
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  refine ⟨q,a,b,?_⟩
  have e : mean q (cost D P)-6*(n : K) ≤ 3*(p : K)/q :=
    sub_le_iff_le_add'.mpr (ratio D P a b bal)
  by_cases t : 0 ≤ mean q (cost D P) - 6*(n : K)
  · apply (pow_le_pow_left₀ t e 3).trans
    change (3*(p : K)/q)^3 ≤ 216*((n : K)*p)^2
    dsimp [q]
    rw [div_div_eq_mul_div,div_pow,div_le_iff₀ (by positivity)]
    calc
      _ = (27*((n : K)*p)^2)*(n*p) := by ring
      _ ≤ (27*((n : K)*p)^2)*(8*(k : K)^3) :=
        mul_le_mul_of_nonneg_left l' (by positivity)
      _ = _ := by ring
  · rw [pow_succ]
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge t)).trans (by positivity)

omit [Fintype V] [DecidableEq V] in
theorem empty (e : P = ∅) :
    ∃ H : Graph V, Preserves G H P ∧ H.card = 0 :=
  ⟨∅,⟨empty_subset _,by simp [e]⟩,rfl⟩

/-- Each further block of length at least 1/q halves the miss probability. -/
theorem geometric (a : 0 ≤ q) (b : q ≤ 1) (l j d : ℕ) (h : 1 ≤ l*q) :
    2^j*(1-q)^(l*j+d) ≤ 1 := by
  have e := sub_nonneg.mpr b
  have v : 2*(1-q)^l ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (2 : K) ≤ 1+l*q by linarith)
      (pow_nonneg e l)).trans (decay a b l)
  have x := pow_le_pow_left₀ (show 0 ≤ 2*(1-q)^l by positivity) v j
  have y := pow_le_pow_left₀ e (show 1-q ≤ 1 by linarith) d
  rw [pow_add,pow_mul,← mul_assoc,← mul_pow]
  exact (mul_le_mul x y (by positivity) (by positivity)).trans (by simp)

/-- Unconditional positive-mass realization with rounded rate. -/
theorem theorem_two_random (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hp : 0 < P.card) :
    ∃ (q : K) (R : Finset V), 0 < q ∧ q ≤ 1 ∧ 0 < mass q R ∧
      (∀ S, Preserves G (output D P S) P) ∧
      cost D P R ≤ mean q (cost D P) ∧
      (mean q (cost D P) - 6*(Fintype.card V : K))^3 ≤
        216*((Fintype.card V : K)*P.card)^2 := by
  obtain ⟨p,_⟩ := card_pos.mp hp
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨p.1⟩
  obtain ⟨q,a,b,z⟩ := rounded (K := K) D P hp hn
  obtain ⟨R,r,s⟩ := attained a.le b (cost D P)
  exact ⟨q,R,a,b,r,fun S => (feasible D P S).1,s,z⟩

end
end ReachabilityPreservers.Bernoulli
