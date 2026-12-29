import OptimalInner.Expansion
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import OptimalInner.StripedBounds
import OptimalInner.Bands
import Mathlib.Data.Fintype.EquivFin

/-! Pages 20 and 30. Use a fixed number k of internal visits per path.
A visit is intact precisely when all f of its private edges survive.
Tree edges and pipe edges do not enter this counting argument. -/
namespace OptimalInner.Product

variable {P E : Type} [DecidableEq E] {k f : ℕ}
variable (paths : Finset P) (kept : Finset E) (core : P → Fin k → Fin f → E)

def intact (p : P) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ∀ j, core p i j ∈ kept)

def broken (p : P) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ j, core p i j ∉ kept)

theorem visit_partition (p : P) :
    (intact kept core p).card + (broken kept core p).card = k := by
  classical
  simpa only [intact, broken, not_forall, Finset.card_univ, Fintype.card_fin]
    using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i => ∀ j, core p i j ∈ kept)

def complete (p : P) : Finset E :=
  (intact kept core p ×ˢ Finset.univ).image (fun z => core p z.1 z.2)

def Private (s : Finset P) (g : P → Fin k → Fin f → E) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ i j l t, g p i j = g q l t → p = q ∧ i = l ∧ j = t

theorem private_budget (hp : paths.Nonempty) (hf : 0 < f)
    (sep : Private paths core) (budget : 2 * kept.card ≤ paths.card * k * f) :
    ∃ p ∈ paths, k ≤ 2 * (broken kept core p).card := by
  classical
  have disj : (paths : Set P).PairwiseDisjoint (complete kept core) := by
    intro p h q h' ne
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨⟨i,j⟩,-,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨l,t⟩,-,eq⟩ := Finset.mem_image.mp h₂
    exact ne (sep p h q h' i j l t eq.symm).1
  have sub : paths.biUnion (complete kept core) ⊆ kept := by
    intro e he
    obtain ⟨p,-,h⟩ := Finset.mem_biUnion.mp he
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2 j
  have num : ∀ p ∈ paths, (complete kept core p).card = (intact kept core p).card * f := by
    intro p h
    unfold complete
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rintro ⟨i,j⟩ ⟨l,t⟩ he
    obtain ⟨-,e₁,e₂⟩ := sep p h p h i j l t he
    exact Prod.ext e₁ e₂
  by_contra! few
  have big : paths.card * k * f < 2 * (paths.biUnion (complete kept core)).card := by
    rw [Finset.card_biUnion disj, Finset.mul_sum, mul_assoc]
    calc
      _ = ∑ _p ∈ paths, k*f := by simp
      _ < _ := by
        apply Finset.sum_lt_sum_of_nonempty hp
        intro p h
        rw [num p h, ← mul_assoc]
        have := visit_partition kept core p
        have := few p h
        exact Nat.mul_lt_mul_of_pos_right (by omega) hf
  exact (not_lt_of_ge budget) (big.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))

end OptimalInner.Product

/-! Claim 6.8. The same stripe table can be used for both parities.
At any given copy the side determines the direction family of the
outgoing pipes and the other family gives the incoming pipes. -/
namespace OptimalInner.Product
open Outer Stripe Core

abbrev Port (m ν : ℕ) := Idx m × Fin ν

structure Assignment (m ν : ℕ) (c h : ℤ) where
  port : ℤ → Port m ν
  inj : Set.InjOn port (letters c h : Set ℤ)
  matching : ∀ z ∈ labels c h, (port z.1).1 = (port z.2).1

variable {m ν : ℕ} {c h a r : ℤ}

theorem assignment_exists (hc : 0 < c) (hh : 0 < h)
    (rowsEq : c = 4*(m : ℤ)^3) (colsEq : h+1 = ν) :
    Nonempty (Assignment m ν c h) := by
  classical
  have hc' : Fintype.card ↥(rows c) = Fintype.card (Idx m) := by
    rw [Fintype.card_coe, (finite_sizes m ν 0).2.1,rows,Int.card_Ico]
    have e : ((4*m^3 : ℕ) : ℤ) = c := by push_cast; exact rowsEq.symm
    omega
  have hh' : Fintype.card ↥(cols h) = Fintype.card (Fin ν) := by
    rw [Fintype.card_coe,Fintype.card_fin,cols,Int.card_Icc]
    omega
  let row := Fintype.equivOfCardEq hc'
  let col := Fintype.equivOfCardEq hh'
  let defaultPort : Port m ν :=
    (row ⟨0,row_mem.mpr ⟨le_rfl,hc⟩⟩,col ⟨0,col_mem.mpr ⟨le_rfl,hh.le⟩⟩)
  let table : ℤ → Port m ν → Prop := fun w p =>
    ∃ i : ↥(rows c), ∃ j : ↥(cols h), entry c h i.val j.val = w ∧ p = (row i,col j)
  let g : ℤ → Port m ν := fun w =>
    if ex : ∃ p, table w p then Classical.choose ex else defaultPort
  have look : ∀ i : ↥(rows c), ∀ j : ↥(cols h),
      g (entry c h i.val j.val) = (row i,col j) := by
    intro i j
    have ex : ∃ p, table (entry c h i.val j.val) p := ⟨_,i,j,rfl,rfl⟩
    dsimp only [g]
    rw [dite_eq_left ex]
    obtain ⟨k,l,h₁,h₂⟩ := Classical.choose_spec ex
    obtain ⟨e₁,e₂⟩ := entry_inj hc hh l.property j.property h₁
    rw [h₂,Subtype.ext e₁,Subtype.ext e₂]
  refine ⟨g,?_,?_⟩
  · intro x hx y hy eq
    obtain ⟨⟨i,j⟩,h₁,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨k,l⟩,h₂,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h₁
    obtain ⟨hk,hl⟩ := Finset.mem_product.mp h₂
    rw [look ⟨i,hi⟩ ⟨j,hj⟩,look ⟨k,hk⟩ ⟨l,hl⟩] at eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    have e : i = k := congrArg Subtype.val (row.injective e₁)
    have e' : j = l := congrArg Subtype.val (col.injective e₂)
    rw [e,e']
  · intro z hz
    obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hjk⟩ := Finset.mem_product.mp mem
    obtain ⟨hj,hk⟩ := Finset.mem_product.mp hjk
    dsimp only
    rw [look ⟨i,hi⟩ ⟨j,hj⟩,look ⟨i,hi⟩ ⟨k,hk⟩]

variable (A : Assignment m ν c h)

def sinkEnd (e : Arc) := (e.1,A.port e.2)
def sourceEnd (e : Arc) := (advance e.1 e.2,A.port e.2)

theorem letter_arc {e : Arc} (he : e ∈ arcs a r (labels c h)) :
    e.2 ∈ letters c h := by
  obtain ⟨d,hd,i,-,rfl⟩ := arc_iff.mp he
  obtain ⟨hx,hy⟩ := alpha c h _ (family_iff.mp hd).1.2
  change coord _ _ _ ∈ _
  unfold coord
  split <;> assumption

theorem claim_6_8 (a r : ℤ) :
    Set.InjOn (sinkEnd A) (arcs a r (labels c h) : Set Arc) ∧
    Set.InjOn (sourceEnd A) (arcs a r (labels c h) : Set Arc) := by
  constructor
  · intro e he f hf eq
    exact Prod.ext (Prod.mk.inj eq).1 (A.inj (letter_arc he) (letter_arc hf) (Prod.mk.inj eq).2)
  · rintro ⟨p,x⟩ hp ⟨q,y⟩ hq eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    have h : x = y := A.inj (letter_arc hp) (letter_arc hq) f
    subst y
    have ep : p = q := by
      apply track_injective x x 1
      change follow x x p = follow x x q
      simpa only [follow,coord,ite_self] using (show advance p x = advance q x from e)
    rw [ep]

end OptimalInner.Product

/-! The private core portions of internal visits are disjoint. The edge
identifier is the actual outer copy paired with an unordered pair of grid
vertices. There is no restriction on sharing the rest of a route. -/
namespace OptimalInner.Product

open Outer Stripe Core

variable {c h a r : ℤ} {m ν f k : ℕ} (A : Assignment m ν c h)

def before (d : Label) (n : ℕ) := coord d.2.1 d.2.2 (!(atV d n).side)
def after (d : Label) (n : ℕ) := coord d.2.1 d.2.2 (atV d n).side

theorem before_arc (d : Label) (i : ℕ) : before d (i+1) = (arc d i).2 := by
  unfold before arc atV
  rw [track, follow, side_advance, Bool.not_not]

theorem matching_visit {d : Label} (hd : d ∈ family a r (labels c h)) (n : ℕ) :
    before d n ∈ letters c h ∧ after d n ∈ letters c h ∧
    (A.port (before d n)).1 = (A.port (after d n)).1 := by
  have hz := (family_iff.mp hd).1.2
  obtain ⟨hx,hy⟩ := alpha c h _ hz
  have eq := A.matching _ hz
  unfold before after
  cases (atV d n).side
  · exact ⟨hy,hx,eq.symm⟩
  · exact ⟨hx,hy,eq⟩

def visit (d : Label) (n : ℕ) : PairId m ν :=
  ((A.port (before d n)).1,(A.port (before d n)).2,(A.port (after d n)).2)

theorem visit_inj (hc : 0 < c) (hh : 0 < h) (er : r = radius c h) (ha : 8*r ≤ a)
    {d e : Label} (hd : d ∈ family a r (labels c h)) (he : e ∈ family a r (labels c h))
    {i j : ℕ} (copyEq : atV d i = atV e j) (pairEq : visit A d i = visit A e j) :
    d = e ∧ i = j := by
  obtain ⟨hi₁,hi₂,hi⟩ := matching_visit A hd i
  obtain ⟨hj₁,hj₂,hj⟩ := matching_visit A he j
  obtain ⟨b,t⟩ := Prod.mk.inj pairEq
  obtain ⟨p,q⟩ := Prod.mk.inj t
  have eb : before d i = before e j := A.inj hi₁ hj₁ (Prod.ext b p)
  have ea : after d i = after e j :=
    A.inj hi₂ hj₂ (Prod.ext (hi.symm.trans (b.trans hj)) q)
  have same : d.2 = e.2 := by
    unfold before at eb
    unfold after at ea
    rw [copyEq] at eb ea
    cases hside : (atV e j).side
    · rw [hside] at eb ea
      exact Prod.ext ea eb
    · rw [hside] at eb ea
      exact Prod.ext eb ea
  obtain ⟨⟨sd,zd⟩,-⟩ := family_iff.mp hd
  obtain ⟨⟨se,-⟩,-⟩ := family_iff.mp he
  have hr : 0 < r := by have := radius_pos hc hh; omega
  have hv : Valid r (labels c h) := by rw [er]; exact valid hc hh
  obtain ⟨hx,hy⟩ := hv _ zd
  unfold atV at copyEq
  rw [← same] at copyEq
  obtain ⟨ep,en⟩ := recover hr hx hy (start_info hr ha sd).1 (start_info hr ha se).1 copyEq
  exact ⟨Prod.ext ep same,en⟩

def portion (d : Label) (i : Fin k) (j : Fin f) : Vertex × Finset Pt :=
  (atV d (i.val+1),edge (visit A d (i.val+1),j))

theorem private_visits (hc : 0 < c) (hh : 0 < h) (er : r = radius c h) (ha : 8*r ≤ a) :
    Private (family a r (labels c h)) (portion (k := k) (f := f) A) := by
  intro d hd e he i j l t eq
  obtain ⟨ep,ec⟩ := Prod.mk.inj eq
  obtain ⟨ev,ej⟩ := Prod.mk.inj (edge_inj ec)
  obtain ⟨ed,ei⟩ := visit_inj A hc hh er ha hd he ep ev
  exact ⟨ed,Fin.ext (Nat.succ.inj ei),ej⟩

end OptimalInner.Product

/-! Pages 20 and 29–30. Uniform bounds for the repaired parameters.
The tree and product sizes are explicit premises until the graph
construction supplies them. No count of shared edges is needed. -/
namespace OptimalInner.Product
open Outer Stripe

variable {m ν f a r c h ψ k N C : ℤ}

/-- Number of grid points plus an upper bound from all tree subdivisions.
Each of 8m³ν trees has 128dν²m edges before attachment. -/
theorem inner_size {d : ℤ} (hm : 0 < m) (hn : 0 < ν)
    (ef : m*f = ν^2) (large : d*m^3 ≤ ν) :
    160000*m^3*f^2 + 8*m^3*ν*(128*d*ν^2*m) ≤ 161024*m*ν^4 := by
  have e : m^3*f^2 = m*ν^4 := by
    calc
      _ = m*(m*f)^2 := by ring
      _ = _ := by rw [ef]; ring
  linarith only [e,mul_le_mul_of_nonneg_right large
    (mul_nonneg hm.le (pow_nonneg hn.le 3))]

theorem order_upper (hm : 0 < m)
    (ec : c = 4*m^3) (eh : h+1 = ν) (hh : 0 < h)
    (er : r = radius c h) (ha : 8*r ≤ a)
    (ep : m^2*ψ = ν^3) (hp : 1 ≤ ψ)
    (bound : N ≤ (vertices a r).card * (161024*m*ν^4) +
      ((undirected a r (labels c h)).card : ℤ) * (ψ-1)) :
    N ≤ 322056 * a^3*r*m*ν^4 := by
  have hc : 0 < c := by rw [ec]; exact mul_pos (by decide) (pow_pos hm _)
  have hr : 4 ≤ r := by rw [er]; exact radius_pos hc hh
  have ap : 0 < a := by omega
  have hu := (edge_bounds hc hh er ha).2
  rw [vertices_exact hr ha] at bound
  have eq : c*(h+1)*ψ = 4*m*ν^4 := by
    rw [eh,ec]
    calc
      _ = 4*m*ν*(m^2*ψ) := by ring
      _ = _ := by rw [ep]; ring
  have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ ψ by omega)
  have h₂ := congrArg (fun z : ℤ => 2*a^3*r*z) eq
  have h₃ := Int.natCast_nonneg (undirected a r (labels c h)).card
  linarith only [h₁,h₂,h₃,bound]

theorem core_lower (hm : 0 < m) (hn : 0 < ν)
    (ec : c = 4*m^3) (eh : h+1 = ν) (hh : 0 < h)
    (er : r = radius c h) (ha : 8*r ≤ a)
    (ef : m*f = ν^2) (hk : a ≤ 8*r*k) :
    a^3*r*m^2*ν^4 ≤ 2048*((family a r (labels c h)).card : ℤ)*k*f := by
  have hc : 0 < c := by rw [ec]; exact mul_pos (by decide) (pow_pos hm _)
  have hr : 4 ≤ r := by rw [er]; exact radius_pos hc hh
  have ap : 0 < a := by omega
  have kp : 0 ≤ k := by
    by_contra! neg
    linarith only [hk,ap,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*r by omega) neg.le]
  have fp : 0 ≤ f := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [ef]
    exact sq_nonneg _
  have h₁ := (path_bounds hc hh er ha).1
  rw [eh,ec] at h₁
  rw [ec]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg kp fp)
  have h₃ := congrArg (fun z : ℤ => a^2*r^2*m^2*ν^2*k*z) ef
  have h₄ := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (mul_nonneg (sq_nonneg a) (show 0 ≤ r by omega))
      (mul_nonneg (sq_nonneg m) (pow_nonneg hn.le 4)))
  linarith only [h₂,h₃,h₄]

theorem twice_budget {P : ℤ} (hm : 0 < m) (hN : 0 ≤ N)
    (budget : 1319141376*C ≤ m)
    (size : N ≤ 322056 * a^3*r*m*ν^4)
    (cores : a^3*r*m^2*ν^4 ≤ 2048*P*k*f) :
    2*C*N ≤ P*k*f := by
  linarith only [mul_le_mul_of_nonneg_right budget hN,
    mul_le_mul_of_nonneg_right size hm.le,cores]

end OptimalInner.Product
