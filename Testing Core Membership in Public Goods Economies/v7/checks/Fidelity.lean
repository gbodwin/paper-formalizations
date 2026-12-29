import PublicGoods

/- Direct restatement on Fin n, with coordinate inequalities, finite coalitions
   and explicit [0,1] paths. Specification predicates do not use library definitions. -/
set_option autoImplicit false
noncomputable section
open Set unitInterval
namespace Independent
abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def feasible (x : V n) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def admissible (u : V n → V n) :=
  (∀ x, feasible x → feasible (u x)) ∧ ContinuousOn u {x | feasible x} ∧
  (∀ x y, feasible x → feasible y → (∀ j, x j ≤ y j) → (∃ j, x j < y j) →
    ∀ i, x i = y i → u x i < u y i) ∧
  ∀ x y, feasible x → feasible y → ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ i,
    r*u x i + (1-r)*u y i ≤ u (fun j => r*x j + (1-r)*y j) i
def stable (u : V n → V n) (a : V n) :=
  ∀ C : Finset (Fin n), C.Nonempty → ∀ x : V n, feasible x →
    (∀ j, j ∉ C → x j = 0) → ∃ i ∈ C, u x i ≤ u a i
def efficient (u : V n → V n) (a : V n) :=
  ∀ x, feasible x → (∀ j, u a j ≤ u x j) → ∀ i, u x i = u a i
def rational (u : V n → V n) (a : V n) :=
  ∀ i x, feasible x → (∀ j, j ≠ i → x j = 0) → u x i ≤ u a i
def dom (u : V n → V n) (a x : V n) := feasible x ∧ ∀ i, u x i ≤ u a i
def paths (u : V n → V n) (a : V n) :=
  ∀ x y, dom u a x → dom u a y →
    ∃ f : I → V n, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ ∀ t, dom u a (f t)
def weak (u : V n → V n) (a : V n) := ∀ x, feasible x → ∃ i, u x i ≤ u a i

open PublicGoods

theorem box {x : V n} : feasible x ↔ x ∈ Box :=
  ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩

def model {u : V n → V n} (h : admissible u) : Economy (Fin n) where
  u := u
  range := fun x hx => box.mp (h.1 x (box.mpr hx))
  cont := by simpa only [box,ofPred_mem_eq] using h.2.1
  ext := by
    intro x y hx hy hl
    obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, y j ≤ x j from hl.not_ge)
    exact h.2.2.1 x y (box.mpr hx) (box.mpr hy) hl.le ⟨j,lt_of_not_ge hj⟩
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy r s hr hs he
    rw [show s = 1-r by linarith]
    exact h.2.2.2 x y (box.mpr hx) (box.mpr hy) r hr (by linarith) i

variable (E : Economy (Fin n)) (a : V n)

theorem stable_iff : stable E.u a ↔ E.Core a := by
  classical
  constructor
  · intro h C b hb
    obtain ⟨i,hi,hu⟩ := h C.toFinset (by simpa using hb.1) b (box.mpr hb.2.1)
      (by simpa [Economy.Supported] using hb.2.2.1)
    exact (hb.2.2.2 i (by simpa using hi)).not_ge hu
  intro h C hc b hb hs
  by_contra! hn
  exact h (C : Set (Fin n)) b ⟨hc,box.mp hb,hs,hn⟩

theorem efficient_iff : efficient E.u a ↔ E.Pareto a := by
  constructor
  · exact fun h b hb hl => hl.not_ge fun i => (h b (box.mpr hb) hl.le i).le
  exact fun h b hb hu i => le_antisymm
    ((show E.u b ≤ E.u a from by_contra fun hh => h b (box.mp hb) ⟨hu,hh⟩) i) (hu i)

theorem rational_iff : rational E.u a ↔ E.IR a := by
  constructor
  · intro h i b hb
    exact (hb.2.2.2 i rfl).not_ge (h i b (box.mpr hb.2.1) hb.2.2.1)
  intro h i b hb hs
  by_contra! hn
  exact h i b ⟨singleton_nonempty _,box.mp hb,hs,by simpa using hn⟩

theorem weak_iff : weak E.u a ↔ E.WeakPareto a := by
  constructor
  · intro h b hb hg
    obtain ⟨i,hi⟩ := h b (box.mpr hb)
    exact (hg i).not_ge hi
  intro h b hb
  by_contra! hn
  exact h b (box.mp hb) hn

theorem dom_iff (x : V n) : dom E.u a x ↔ x ∈ E.D a := by
  rw [dom,box]; rfl

theorem paths_iff (ha : feasible a) : paths E.u a ↔ IsPathConnected (E.D a) := by
  constructor
  · intro h
    refine ⟨a,⟨box.mp ha,le_rfl⟩,?_⟩
    intro y hy
    obtain ⟨f,hf,h0,h1,ht⟩ := h a y ⟨ha,fun _ => le_rfl⟩ ((dom_iff E a y).mpr hy)
    exact ⟨⟨⟨f,hf⟩,h0,h1⟩,fun t => (dom_iff _ _ _).mp (ht t)⟩
  intro h x y hx hy
  obtain ⟨p,hp⟩ := h.joinedIn x ((dom_iff E a x).mp hx) y ((dom_iff E a y).mp hy)
  exact ⟨p,p.continuous,p.source,p.target,fun t => (dom_iff _ _ _).mpr (hp t)⟩

variable [NeZero n]
theorem specification {u : V n → V n} (hu : admissible u) (ha : feasible a) :
    (stable u a ↔ weak u a ∧ rational u a ∧ paths u a) ∧
    ((∀ i, a i < 1) → (stable u a ↔ efficient u a ∧ rational u a ∧ paths u a)) ∧
    ∀ O : Oracle, let r := (model hu).tester O a (box.mp ha)
      (r.verdict.accept = true ↔ stable u a) ∧ r.calls ≤ 3*n + 1 := by
  let F := model hu
  change (stable F.u a ↔ weak F.u a ∧ rational F.u a ∧ paths F.u a) ∧
    ((∀ i, a i < 1) → (stable F.u a ↔ efficient F.u a ∧ rational F.u a ∧ paths F.u a)) ∧
    ∀ O : Oracle, let r := F.tester O a (box.mp ha)
      (r.verdict.accept = true ↔ stable F.u a) ∧ r.calls ≤ 3*n + 1
  simp only [stable_iff,weak_iff,rational_iff,paths_iff F a ha,efficient_iff]
  exact ⟨Economy.theorem9_weak (box.mp ha),Economy.theorem9 (box.mp ha),
    fun O => by simpa using Economy.theorem17 O F a (box.mp ha)⟩

def firstOrder (u : V n → V n) (a : V n) (L : Fin n → (V n →L[ℝ] ℝ)) :=
  stable u a ∧ ∀ v : V n → V n, admissible v →
    (∀ i z, DifferentiableAt ℝ (fun x => v x i) z) →
    (∀ i, v a i = u a i) → (∀ i, HasFDerivAt (fun x => v x i) (L i) a) →
    stable v a

omit [NeZero n] in
theorem admissible_model : admissible E.u := by
  refine ⟨fun _ hx => box.mpr (E.range (box.mp hx)), ?_, ?_, ?_⟩
  · simpa only [box,ofPred_mem_eq] using E.cont
  · rintro x y hx hy hl ⟨j,hj⟩
    exact E.ext (box.mp hx) (box.mp hy) ⟨hl,fun hn => hj.not_ge (hn j)⟩
  intro x y hx hy r hr hs i
  exact (E.conc i).2 (box.mp hx) (box.mp hy) hr (sub_nonneg.mpr hs) (by ring)

theorem firstOrder_iff (h : ∀ i, 0 < a i ∧ a i < 1) (L : Fin n → (V n →L[ℝ] ℝ))
    (hd : ∀ i, HasFDerivAt (fun x => E.u x i) (L i) a) :
    firstOrder E.u a L ↔ ∀ i, L i a = 0 := by
  rw [← show E.Certified a L ↔ ∀ i, L i a = 0 from Economy.local_iff h hd]
  constructor
  · rintro ⟨hc,hh⟩
    refine ⟨(stable_iff E a).mp hc, ?_⟩
    exact fun F hs he hg => (stable_iff F a).mp
      (hh F.u (admissible_model F) hs (fun i => congrFun he i) hg)
  rintro ⟨hc,hh⟩
  refine ⟨(stable_iff E a).mpr hc, ?_⟩
  intro v hv hs he hg
  exact (stable_iff (model hv) a).mpr (hh (model hv) hs (funext he) hg)

theorem radial_limit (h : ∀ i, 0 < a i ∧ a i < 1) (L : Fin n → (V n →L[ℝ] ℝ))
    (hd : ∀ i, HasFDerivAt (fun x => E.u x i) (L i) a) :
    firstOrder E.u a L ↔ ∀ i, E.du a a i = 0 := by
  have he (i : Fin n) : E.du a a i = L i a := by
    apply tendsto_nhds_unique (E.du_limit h a i)
    simpa only [smul_eq_mul,div_eq_inv_mul] using ((hd i).hasLineDerivAt a).tendsto_slope_zero_right
  simp_rw [he]
  exact firstOrder_iff E a h L hd

omit [NeZero n] in
theorem epsilon_test (ε K : ℝ) (he : 0 < ε) (hk : 0 < K) (hb : E.CostBound K) :
    let r := E.approximate a ε K he hk hb
    r.rounds ≤ n * ⌈K/ε⌉₊ + 1 ∧
      (match r.result with
       | .accept _ => ∀ C : Finset (Fin n), C.Nonempty → ∀ b : V n, feasible b →
           (∀ i, i ∉ C → b i = 0) → ∃ i ∈ C, E.u b i ≤ E.u a i + ε
       | .reject _ _ _ => ¬ stable E.u a) := by
  dsimp only
  refine ⟨by simpa using (E.approximate a ε K he hk hb).bound, ?_⟩
  cases (E.approximate a ε K he hk hb).result with
  | accept h =>
    intro C hC b hb hs
    by_contra! hn
    exact h ⟨C,b,hC,box.mp hb,hs,hn⟩
  | reject C b h => exact fun hs => (stable_iff E a).mp hs C b h

end Independent

namespace Independent
open PublicGoods Set Filter Topology

/-- No reuse of either Bool witness or an economy projection in these two checks. -/
def swapF (x : V 2) : V 2 := fun i => if i = 0 then x 1 else x 0
def edgeF : V 2 := fun i => if i = 0 then 0 else 1

theorem independent_cap :
    admissible swapF ∧ feasible edgeF ∧ stable swapF edgeF ∧ ¬ efficient swapF edgeF := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x hx i
    unfold swapF; split <;> exact hx _
  · exact (continuous_pi fun i => by unfold swapF; split <;> exact continuous_apply _).continuousOn
  · rintro x y _ _ _ ⟨j,hj⟩ i he
    fin_cases i <;> fin_cases j <;> norm_num [swapF] at hj he ⊢ <;> linarith
  · intro x y _ _ r _ _ i
    fin_cases i <;> norm_num [swapF]
  · intro i; fin_cases i <;> norm_num [edgeF]
  · rintro C ⟨j,hj⟩ x hx hs
    by_cases h : 0 ∈ C
    · exact ⟨0,h,by simpa [swapF,edgeF] using (hx 1).2⟩
    refine ⟨j,hj,?_⟩
    fin_cases j
    · exact (h hj).elim
    norm_num [swapF,edgeF,hs 0 h]
  intro he
  have hh := he 1 (fun _ => ⟨zero_le_one,le_rfl⟩) (by
    intro i; fin_cases i <;> norm_num [swapF,edgeF]) 1
  norm_num [swapF,edgeF] at hh

def twoF (x : V 2) : V 2 := fun i =>
  if i = 0 then (1-x 0+x 1)/2 else (x 0+2*x 1)/3

theorem independent_affine :
    admissible twoF ∧ efficient twoF 1 ∧
    (∀ x, feasible x → min (twoF x 0 - twoF 1 0) (twoF x 1 - twoF 1 1) ≤ 0) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x hx i
    fin_cases i <;> norm_num [twoF] <;> constructor <;> linarith [hx 0,hx 1]
  · apply Continuous.continuousOn
    apply continuous_pi; intro i
    fin_cases i <;> norm_num [twoF] <;> fun_prop
  · rintro x y _ _ hl ⟨j,hj⟩ i he
    fin_cases i <;> fin_cases j <;> norm_num [twoF] at hj he ⊢ <;> linarith
  · intro x y _ _ r _ _ i
    fin_cases i <;> norm_num [twoF] <;> linarith
  · intro x hx hu i
    have hh := hu 1
    norm_num [twoF] at hh
    have he : x = 1 := by ext j; fin_cases j <;> norm_num <;> linarith [hx 0,hx 1]
    rw [he]
  intro x hx
  apply (min_le_right _ _).trans
  norm_num [twoF]
  linarith [hx 0,hx 1]

def fall (r : ℝ) : V 2 := fun i => if i = 0 then -r else r-1
def score (r : ℝ) := min ((2*r-1)/2) ((r-2)/3)

theorem independent_direction :
    (∀ v : V 2, (v 0 ≤ 0 ∧ v 1 ≤ 0 ∧ v 0 + v 1 = -1) ↔
      ∃ r ∈ Icc (0:ℝ) 1, v = fall r) ∧
    (∀ r i, Tendsto (fun t : ℝ => (twoF (1+t • fall r) i - twoF 1 i)/t)
      (𝓝[>] 0) (𝓝 (if i = 0 then (2*r-1)/2 else (r-2)/3))) ∧
    (∀ r ∈ Icc (0:ℝ) 1, score r ≤ score 1 ∧ (score r = score 1 ↔ r = 1)) ∧
    0 < (2*(1:ℝ)-1)/2 ∧ fall 1 1 = 0 := by
  refine ⟨?_,?_,?_,by norm_num,by norm_num [fall]⟩
  · intro v
    constructor
    · rintro ⟨h0,h1,he⟩
      refine ⟨-v 0,⟨by linarith,by linarith⟩,?_⟩
      ext i; fin_cases i <;> norm_num [fall]; linarith
    rintro ⟨r,⟨hr,hu⟩,rfl⟩
    norm_num [fall]; constructor <;> first | linarith | constructor <;> linarith
  · intro r i
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    fin_cases i <;> norm_num [twoF,fall] <;> field_simp <;> ring
  rintro r ⟨_,hu⟩
  have hm : score r ≤ (r-2)/3 := min_le_right _ _
  have he : score 1 = -1/3 := by norm_num [score]
  refine ⟨by linarith,fun h => by linarith,fun h => by rw [h]⟩

variable {n : ℕ} [NeZero n] (E : Economy (Fin n)) (a : V n)

theorem capped_first_order (ha : feasible a) (L : Fin n → (V n →L[ℝ] ℝ))
    (hs : ∀ i x, DifferentiableAt ℝ (fun y => E.u y i) x)
    (hd : ∀ i, HasFDerivAt (fun x => E.u x i) (L i) a) :
    firstOrder E.u a L ↔ (∀ x, feasible x → ∃ i, L i x ≤ L i a) ∧
      ∀ i, 0 ≤ L i a := by
  have he : firstOrder E.u a L ↔ E.Certified a L := by
    constructor
    · rintro ⟨hc,hh⟩
      exact ⟨(stable_iff E a).mp hc,fun F hF hv hg => (stable_iff F a).mp
        (hh F.u (admissible_model F) hF (fun i => congrFun hv i) hg)⟩
    rintro ⟨hc,hh⟩
    exact ⟨(stable_iff E a).mpr hc,fun v hv hF he' hg =>
      (stable_iff (model hv) a).mpr (hh (model hv) hF (funext he') hg)⟩
  rw [he,Economy.capped_local_iff (box.mp ha) hd hs]
  simp [Economy.CommonGain,box]

theorem finite_machine (ha : feasible a) (o : Economy.Solver) :
    let r := E.machine o a (box.mp ha)
    (r.answer = true ↔ stable E.u a) ∧ r.calls ≤ 5*n + 2 ∧ r.steps ≤ 14*n + 9 := by
  simp only [stable_iff]
  simpa using Economy.theorem17_finite o E a (box.mp ha)
end Independent

namespace Independent
open PublicGoods
open PublicGoods.Economy.Transport

theorem transfer_bound {n : ℕ} [NeZero n] {u : V n → V n}
    (hu : admissible u) {a : V n} (ha : feasible a) (o : Backend) :
    let r := decideCore o (model hu) a (box.mp ha)
    (r.answer = true ↔ stable u a) ∧ r.calls ≤ 3*n+2 ∧ r.instructions ≤ 5*n+5 ∧
      3*r.payload.length ≤ (n+1)*(n+2)*(n+3) := by
  obtain ⟨h,hq,ht,he,hw⟩ := batch_bound o (model hu) a (box.mp ha)
  simp only [Fintype.card_fin] at hq ht hw
  refine ⟨h.trans (stable_iff (model hu) a).symm,hq,ht,?_⟩
  rw [he]
  exact hw.trans_eq (by ring)

theorem transfer_sharp {n : ℕ} [NeZero n] :
    ∃ u : V n → V n, ∃ hu : admissible u, ∃ ha : feasible (1:V n), ∃ o : Backend,
      stable u 1 ∧ 3*(decideCore o (model hu) 1 (box.mp ha)).payload.length =
        (n+1)*(n+2)*(n+3) := by
  let E := mean (Fin n)
  have ha : (1 : V n) ∈ Box := ⟨zero_le_one,le_rfl⟩
  refine ⟨E.u,admissible_model E,box.mpr ha,sparse,(stable_iff E 1).mpr mean_stable,?_⟩
  have h := exact_payload ha
  simp only [Fintype.card_fin] at h
  exact h.trans (by ring)

/-- Check the three-agent arithmetic directly with positive drop amounts.
The third payoff is written as the minimum of three affine functions. -/
def raw3 (x : V 3) : V 3 := fun i =>
  if i = 0 then (3 + 6*x 0 - 9*(x 0)^2 + 4*x 1 + x 2)/9 else
  if i = 1 then (3 + 6*x 1 - 9*(x 1)^2 + 4*x 0 + x 2)/9 else
  (x 0+x 1+x 2 + min (5+10*x 0) (min (15*x 1) (3+12*x 2)))/18

theorem raw3_matches : raw3 = Counterexamples.Trap.game.u := by
  ext x i
  have he (a b : ℝ) : min (15+a) (15+b) = 15+min a b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (by linarith)]
    rw [min_eq_right h,min_eq_right (by linarith)]
  fin_cases i <;> norm_num [raw3,Counterexamples.Trap.game,Counterexamples.Trap.pay,
    Counterexamples.Trap.pair,Counterexamples.Trap.kink,mass,Fin.sum_univ_three]
  · ring
  · ring
  rw [show 5+10*x 0 = 15+10*(x 0-1) by ring,
    show 15*x 1 = 15+15*(x 1-1) by ring,show 3+12*x 2 = 15+12*(x 2-1) by ring,he,he]
  ring

theorem raw3_fails : admissible raw3 ∧ efficient raw3 1 ∧ rational raw3 1 ∧
    ¬ stable raw3 1 ∧
    (∀ x, feasible x → x 0 = 0 ∨ x 1 = 0 → ∀ C : Finset (Fin 3),
      C.Nonempty → (∀ j, j ∉ C → x j = 0) → ∃ i ∈ C, raw3 x i ≤ raw3 1 i) := by
  rw [raw3_matches]
  let E := Counterexamples.Trap.game
  refine ⟨admissible_model E,(efficient_iff E 1).mpr Counterexamples.Trap.pareto,
    (rational_iff E 1).mpr Counterexamples.Trap.singleton_safe,
    fun h => (stable_iff E 1).mp h _ _ Counterexamples.Trap.joint,?_⟩
  intro x hx hzero C hc hs
  by_contra! hn
  have hb : E.Blocks 1 (C : Set (Fin 3)) x := ⟨hc,box.mp hx,hs,hn⟩
  obtain ⟨h0,h1,_⟩ := Counterexamples.Trap.indispensable hb
  exact hzero.elim h0.ne' h1.ne'

def score3 (a b c : ℝ) := min ((12*a-4*b-c)/9)
  (min ((12*b-4*a-c)/9) ((-1-max (10*a) (max (15*b) (12*c)))/18))

theorem raw3_optimizer (a b c : ℝ) (h : a+b+c=1) :
    score3 a b c ≤ -5/18 ∧
    (score3 a b c = -5/18 ↔ a = 2/5 ∧ b = 4/15 ∧ c = 1/3) := by
  let m := max (10*a) (max (15*b) (12*c))
  have hu : 10*a ≤ m ∧ 15*b ≤ m ∧ 12*c ≤ m := by
    rw [← max_le_iff,← max_le_iff]
  have hbound : score3 a b c ≤ (-1-m)/18 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by linarith,fun _ => ⟨by linarith,by linarith,by linarith⟩,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  norm_num [score3]
end Independent

namespace Independent
open PublicGoods PublicGoods.Exact
variable {n k : ℕ}

/-- Evaluate an input table directly as a real lower envelope. -/
noncomputable def table (D : Fin n → Fin (k+1) → Row n) (x : V n) (i : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j =>
    ((D i j).bias : ℝ) + ∑ t, ((D i j).coeff t : ℝ)*x t

theorem table_valid (D : Data n k) (a : QV n) :
    (run D a).isSome = true ↔
    feasible (fun i => (a i : ℝ)) ∧ (∀ i j t, t ≠ i → 0 < (D i j).coeff t) ∧
    ∀ x, feasible x → feasible (table D x) := by
  change (run D a).isSome = true ↔ feasible (liftQ a) ∧ _
  simp only [run,box,← feasible_iff]
  split
  · rename_i h
    exact iff_of_true rfl ⟨h.1,h.2.1,fun _ hx => ((valid_iff D).mp h.2).2 hx⟩
  rename_i h
  exact iff_of_false (by simp) fun g => h ⟨g.1,(valid_iff D).mpr ⟨g.2.1,fun x hx => g.2.2 x hx⟩⟩

theorem table_verdict (D : Data n k) (a : QV n) (r : Report n) (h : run D a = some r) :
    admissible (table D) ∧ feasible (fun i => (a i:ℝ)) ∧
    (r.finding = none ↔ stable (table D) (fun i => (a i:ℝ))) ∧
    (∀ w, r.finding = some w → w.ids ≠ [] ∧ feasible (fun i => (w.point i:ℝ)) ∧
      (∀ i, i ∉ w.ids → w.point i = 0) ∧ (0 : ℝ) < w.value ∧
      ∀ i ∈ w.ids, table D (fun t => (a t:ℝ)) i + w.value ≤
        table D (fun t => (w.point t:ℝ)) i) ∧
    r.calls ≤ 2^n ∧ r.volume ≤ r.calls * budget (n*(k+1)) n := by
  obtain ⟨ha,hd,rfl⟩ := (run_ok _ _ _).mp h
  let E := economy D hd
  refine ⟨admissible_model E,box.mpr ((feasible_iff _).mp ha),
    (classify_iff D hd a).trans (stable_iff E _).symm,?_,classify_bound D a⟩
  intro w hw
  obtain ⟨hne,hf,hs,hv,hg⟩ := of_decide_eq_true (classify_some _ _ _ hw)
  refine ⟨hne,box.mpr ((feasible_iff _).mp hf),hs,Rat.cast_pos.mpr hv,fun i hi => ?_⟩
  change pay D (liftQ a) i + w.value ≤ pay D (liftQ w.point) i
  rw [add_comm,← cast_pay,← cast_pay,← Rat.cast_add,Rat.cast_le]
  exact hg i hi

/-- Compare a solver result with all real, supported feasible competitors,
    directly using coefficient sums and the original utility reference. -/
theorem table_max (D : Data n k) (a : QV n) (ha : feasibleQ a) (hd : Valid D)
    (C : List (Fin n)) (hne : C ≠ []) :
    let u := Exact.gain D a C
    feasible (fun i => (u.point i:ℝ)) ∧ (∀ i, i ∉ C → u.point i = 0) ∧
    (∀ i ∈ C, ∀ j, (u.value:ℝ) + table D (fun t => (a t:ℝ)) i ≤
      (D i j).bias + ∑ t, ((D i j).coeff t:ℝ) * (u.point t:ℝ)) ∧
    ∀ x : V n, feasible x → (∀ i, i ∉ C → x i = 0) → ∀ z : ℝ,
      (∀ i ∈ C, ∀ j, z + table D (fun t => (a t:ℝ)) i ≤
        (D i j).bias + ∑ t, ((D i j).coeff t:ℝ) * x t) → z ≤ u.value := by
  obtain ⟨hx,hf,_,hr,hu⟩ := gain_spec D a C
  refine ⟨box.mpr hx,fun i hi => Rat.cast_eq_zero.mp
    (hf i hi : ((Exact.gain D a C).point i : ℝ) = 0),fun i hi => ?_,?_⟩
  · exact (le_pay _ _ _ _).mp ((gain_iff _ _ _ _ _).mp hr i hi)
  intro x hb hs z hz
  have hg (i) (hi : i ∈ C) : z + pay D (liftQ a) i ≤ pay D x i :=
    (le_pay _ _ _ _).mpr (hz i hi)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil C hne
  have hm := ((valid_iff _).mp hd).2
  have ha' : 0 ≤ pay D (liftQ a) i := (hm ((feasible_iff _).mp ha)).1 i
  have hb' : pay D x i ≤ 1 := (hm (box.mp hb)).2 i
  exact hu x (box.mp hb) hs z (by linarith [hg i hi]) ((gain_iff _ _ _ _ _).mpr hg)

end Independent

namespace Independent
open PublicGoods PublicGoods.Exact
variable {n k : ℕ}

/-- Independent statement using the finite-coalition and real-action definition. -/
theorem rational_controller [NeZero n] (D : Data n k) (a : QV n) :
    ((validatedBatch D a).isSome = true ↔
      feasible (fun i => (a i:ℝ)) ∧ (∀ i j t, t ≠ i → 0 < (D i j).coeff t) ∧
      ∀ x, feasible x → feasible (table D x)) ∧
    ∀ r, validatedBatch D a = some r →
      (r.answer = true ↔ stable (table D) (fun i => (a i:ℝ))) ∧ r.calls ≤ 3*n+2 ∧
      (r.answer = true ↔ (classify D a).finding = none) := by
  constructor
  · rw [← table_valid]
    unfold validatedBatch run
    split <;> rfl
  intro r hr
  obtain ⟨hd,_,_,he,hc⟩ := validatedBatch_spec _ _ _ hr
  exact ⟨he.trans (stable_iff _ _).symm,hc,he.trans (classify_iff _ hd _).symm⟩

/-- The matrix inequalities use every real array of independently chosen rows. -/
theorem checked_dual (D : Data n k) (hd : Valid D) (ids : List (Fin n))
    (x : QV n) (hx : feasibleQ x) (hf : ∀ i, i ∉ ids → x i = 0) (w : MatrixQ n)
    (hw : priceCheck D ids x w = true) :
    let S := ids.toFinset
    (∀ i j : S, 0 ≤ w i j) ∧ (∑ i : S, ∑ j : S, w i j) = 1 ∧
    ∀ Y : S → S → ℝ, (∀ i j, 0 ≤ Y i j ∧ Y i j ≤ x j.val) →
      (∑ i : S, ∑ j : S, (if i = j then
        table D (fun t => if h : t ∈ S then Y i ⟨t,h⟩ else 0) i.val -
          table D (fun t => (x t : ℝ)) i.val else Y j j - Y i j) * (w i j : ℝ)) ≤ 0 := by
  have hf' : Free ids (liftQ x) := fun i hi => by simp [liftQ,hf i hi]
  have hp := priceCheck_sound D hd ids x hx hf' w hw
  obtain ⟨ha,hb⟩ := hp.weights
  simp only [price_entry] at ha hb
  refine ⟨fun i j => Rat.cast_nonneg.mp (ha i j),?_,fun Y hy => ?_⟩
  · exact_mod_cast hb
  have hm := hp.2.2 Y (fun i => ⟨fun j => (hy i j).1,fun j => (hy i j).2⟩)
  have he : pad ids.toFinset (PublicGoods.restrict ids.toFinset (liftQ x)) = liftQ x :=
    pad_restrict _ (fun i hi => hf' i (fun e => hi (List.mem_toFinset.mpr e)))
  simp only [price_apply,Economy.margin,Economy.project] at hm
  unfold PublicGoods.restrict at hm
  unfold PublicGoods.restrict at he
  rw [he] at hm
  have hpad (i : ids.toFinset) : pad ids.toFinset (Y i) =
      (fun t => if h : t ∈ ids.toFinset then Y i ⟨t,h⟩ else 0) := by
    ext j
    by_cases h : j ∈ ids.toFinset <;> simp [pad,h]
  simp_rw [hpad] at hm
  exact hm

end Independent

namespace Independent
open PublicGoods PublicGoods.Exact
variable {n : ℕ}
def reductions (S : Finset (Fin n)) (w : MatrixQ n) (x : QV n) (v : S → ℝ) :=
  (∀ i : S, 0 ≤ v i ∧ v i ≤ x i.val) ∧ (∀ i : S, w i i = 0 → v i = 0) ∧
  ∀ i : S, v i * (∑ j : S, (w j i:ℝ)) ≤ ∑ j : S, v j * (w i j:ℝ)

theorem reduction_equiv (S : Finset (Fin n)) (w : MatrixQ n) (x : QV n) (v : S → ℝ) :
    reductions S w x v ↔ v ∈ LP (PublicGoods.restrict S (liftQ x)) (price S w) 0 := by
  simp only [reductions,LP,mem_ofPred_eq,Eligible,price_diag,Rat.cast_eq_zero,
    neg_zero,price_flow,sub_nonneg]
  exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2⟩,
    fun h => ⟨fun i => ⟨h.1.1 i,h.1.2 i⟩,h.2⟩⟩

theorem checked_residual (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (hp : ∀ i j : ids.toFinset, 0 ≤ w i j)
    (r : ℚ × QV n) (hr : residualCheck ids w x r = true) :
    let S := ids.toFinset
    ∃ v : S → ℝ, reductions S w x v ∧ (r.1:ℝ) = ∑ i : S, ((x i : ℝ) - v i) ∧
      (∀ i : S, (r.2 i:ℝ) = x i - v i) ∧ (∀ i, i ∉ ids → r.2 i = 0) ∧
      ∀ u, reductions S w x u → ∑ i, u i ≤ ∑ i, v i := by
  have hm : Monotone (price ids.toFinset w) := by
    intro Y Z h
    rw [price_apply,price_apply]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (h i j) (Rat.cast_nonneg.mpr (hp i j))
  obtain ⟨⟨v,hv,he⟩,hmin⟩ := (packQ_spec ids w x hx hm r).mp hr
  rw [← he] at hmin
  refine ⟨v,(reduction_equiv _ _ _ _).mpr hv,congrArg Prod.fst he.symm,?_,?_,
    fun u hu => (Economy.pack_iff.mp hmin) ((reduction_equiv _ _ _ _).mp hu)⟩
  · intro i
    simpa only [Economy.packed,pad_val,liftPack,liftQ,Pi.sub_apply,PublicGoods.restrict]
      using congrFun (congrArg Prod.snd he.symm) i.val
  intro i hi
  have hz := congrFun (congrArg Prod.snd he.symm) i
  simpa [Economy.packed,pad,hi,liftPack,liftQ] using hz
end Independent

namespace Independent
open PublicGoods PublicGoods.Exact PublicGoods.Exact.Bits
variable {n k b : ℕ}

/-- Include every real feasible pair and every constraint, without relying on Job.Primal. -/
def region (L : Job n) (x : V n) (z : ℝ) :=
  feasible x ∧ ∀ i : Fin L.length, ((L.get i).1:ℝ)*z ≤
    ((L.get i).2.bias:ℝ) + ∑ j, ((L.get i).2.coeff j:ℝ)*x j

theorem lp_check (L : Job n) (t : Ticket L) (ok : shortCheck b L t = true) :
    region L (fun i => (t.x i : ℝ)) t.z ∧
    ∀ y v, region L y v → v ≤ t.z := by
  obtain ⟨⟨hb,hr⟩,hu⟩ := shortCheck_sound ok
  refine ⟨⟨box.mpr hb,fun i => hr _ (List.get_mem L i)⟩,?_⟩
  intro y v h
  apply hu y v
  refine ⟨box.mp h.1,fun r h' => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h'
  exact h.2 i

theorem any_supplier [NeZero n] (f : Provider) (D : Data n k) (a : QV n)
    (r : Meter) (hr : complete f b D a = some r) (ok : r.verified = true) :
    admissible (table D) ∧ feasible (fun i => (a i:ℝ)) ∧
      (r.answer = true ↔ stable (table D) (fun i => (a i:ℝ))) := by
  obtain ⟨hd,ha,he⟩ := accepted f D a r hr ok
  exact ⟨admissible_model (economy D hd),box.mpr ((feasible_iff _).mp ha),
    he.trans (stable_iff _ _).symm⟩

theorem bounded_controller [NeZero n] (f : Provider) (hf : Standard f)
    (D : Data n k) (a : QV n) (hi : Input b D a)
    (ha : feasible (fun i => (a i:ℝ))) (hs : ∀ i j t, t ≠ i → 0 < (D i j).coeff t)
    (hv : ∀ x, feasible x → feasible (table D x)) :
    ∃ r, complete f b D a = some r ∧ r.verified = true ∧
      (r.answer = true ↔ stable (table D) (fun i => (a i:ℝ))) ∧
      r.calls ≤ 3*n+2 ∧ r.volume ≤ communication n k b := by
  have hx := (table_valid D a).mpr ⟨ha,hs,hv⟩
  unfold run at hx
  split at hx
  next h =>
    have hv' := (validate_iff f hf hi).mpr h
    have hr : complete f b D a = some (reduceLP f b D a) := by simp [complete,hv']
    obtain ⟨hd,_,he,hc,hb,ho⟩ := complete_spec f hf hi _ hr
    exact ⟨_,hr,ho,he.trans (stable_iff _ _).symm,hc,hb⟩
  contradiction
end Independent
