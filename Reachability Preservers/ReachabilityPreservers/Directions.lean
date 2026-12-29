import ReachabilityPreservers.Grid
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Fintype.BigOperators

namespace ReachabilityPreservers.Directions
open Finset Parabola

abbrev Vec (r : ℕ) := Fin r → ℕ
abbrev Path (r : ℕ) := Vec r × Vec r × ℕ
variable {r : ℕ}

def vertex (j : ℕ) (x : Vec r) (y : ℕ) : Point := (j,Encodable.encode x,y)

theorem same {j k y z : ℕ} {x u : Vec r} :
    vertex j x y = vertex k u z ↔ j = k ∧ x = u ∧ y = z := by
  simp only [vertex,Prod.mk.injEq,Encodable.encode_injective.eq_iff]

def norm (d : Vec r) := ∑ i, (d i)^2
def xs (a : Path r) (j : ℕ) : Vec r := fun i => a.2.1 i + j*a.1 i
def ys (a : Path r) (j : ℕ) := a.2.2 + j*norm a.1
def pos (a : Path r) (j : ℕ) := vertex j (xs a j) (ys a j)
def edge (a : Path r) (j : ℕ) := (pos a j,pos a (j+1))
def edges (A : Finset (Path r)) (l : ℕ) :=
  (A ×ˢ range l).image fun z => edge z.1 z.2
def pairs (A : Finset (Path r)) (l : ℕ) :=
  A.image fun a => (pos a 0,pos a l)
def score (W : ℕ) (d : Vec r) (j : ℕ) (x : Vec r) (y : ℕ) :=
  y + ∑ i, cost W (d i) j (x i) 0

theorem advance_score (W : ℕ) (d : Vec r) (a : Path r) (j : ℕ)
    (inside : ∀ i, xs a (j+1) i ≤ W) :
    score W d j (xs a j) (ys a j) ≤ score W d (j+1) (xs a (j+1)) (ys a (j+1)) ∧
    (score W d j (xs a j) (ys a j) = score W d (j+1) (xs a (j+1)) (ys a (j+1)) ↔
      a.1 = d) := by
  let f := fun i => cost W (d i) j (xs a j i) 0
  let g := fun i => cost W (d i) (j+1) (xs a (j+1) i) ((a.1 i)^2)
  have step (i) : f i ≤ g i ∧ (f i = g i ↔ a.1 i = d i) := by
    have x : xs a (j+1) i = xs a j i + a.1 i := by simp [xs,add_mul,add_assoc]
    have k := cost_step W (d i) j (xs a j i) 0 (a.1 i) (a.1 i+d i+1)
      (by omega) (by omega) (by rw [← x]; exact inside i)
    rw [zero_add,← x] at k
    exact ⟨k.1,eq_comm.trans k.2.2⟩
  have eq : score W d (j+1) (xs a (j+1)) (ys a (j+1)) = ys a j + ∑ i, g i := by
    simp only [score,g,cost,zero_add,ys,add_mul,one_mul,norm,sum_add_distrib]
    ring
  rw [eq]
  change ys a j + (∑ i, f i) ≤ _ ∧ (ys a j + (∑ i, f i) = _ ↔ _)
  have le : ∀ i ∈ univ, f i ≤ g i := fun i _ => (step i).1
  rw [Nat.add_left_cancel_iff,sum_eq_sum_iff_of_le le]
  exact ⟨Nat.add_le_add_left (sum_le_sum le) _,
    fun h => funext (fun i => (step i).2.mp (h i (mem_univ _))),
    fun e i _ => (step i).2.mpr (congrFun e i)⟩

variable {A : Finset (Path r)} {W l : ℕ} {H : Graph Point}

def fits (A : Finset (Path r)) (W l : ℕ) :=
  ∀ a ∈ A, ∀ j ≤ l, ∀ i, xs a j i ≤ W

theorem constant_score (fit : fits A W l) {a} (ha : a ∈ A) (j) (hj : j ≤ l) :
    score W a.1 0 (xs a 0) (ys a 0) = score W a.1 j (xs a j) (ys a j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih (by omega)).trans ((advance_score W a.1 a j (fit a ha _ hj)).2.mpr rfl)

theorem trace (fit : fits A W l) (sub : H ⊆ edges A l) (a : Path r) {z : Point}
    (h : Reach H (pos a 0) z) :
    ∀ j x y, z = vertex j x y →
    score W a.1 0 (xs a 0) (ys a 0) ≤ score W a.1 j x y ∧
    (score W a.1 0 (xs a 0) (ys a 0) = score W a.1 j x y →
      x = xs a j ∧ y = ys a j ∧ ∀ k < j, edge a k ∈ H) := by
  induction h with
  | refl =>
    intro j x y eq
    obtain ⟨rfl,rfl,rfl⟩ := same.mp eq
    exact ⟨le_rfl,fun _ => ⟨rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | tail _ he ih =>
    obtain ⟨⟨b,i⟩,hb,eq⟩ := mem_image.mp (sub he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    intro j x y v
    obtain ⟨rfl,rfl,rfl⟩ := same.mp v
    obtain ⟨ha,ta⟩ := ih i (xs b i) (ys b i) rfl
    obtain ⟨u,t⟩ := mem_product.mp hb
    obtain ⟨hb,tb⟩ := advance_score W a.1 b i (fit b u _ (mem_range.mp t))
    refine ⟨ha.trans hb,fun e => ?_⟩
    dsimp only at e
    have dir := tb.mp (by omega)
    obtain ⟨ex,ey,old⟩ := ta (by omega)
    have ba : b = a := by
      apply Prod.ext dir
      apply Prod.ext
      · funext k
        have eq := congrFun ex k
        simp [xs,dir] at eq
        exact eq
      · simpa [ys,dir] using ey
    subst b
    refine ⟨rfl,rfl,fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
    · exact old _ lt
    · exact he

theorem inject {a b : Path r} {j k : ℕ} (h : edge a j = edge b k) : a = b ∧ j = k := by
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨rfl,x,y⟩ := same.mp e
  have d : a.1 = b.1 := by
    funext i
    have c := congrFun x i
    have g := congrFun (same.mp f).2.1 i
    simp only [xs,add_mul,one_mul] at c g
    omega
  refine ⟨Prod.ext d (Prod.ext ?_ ?_),rfl⟩
  · funext i
    simpa [xs,d] using congrFun x i
  · simpa [ys,d] using y

theorem lower (fit : fits A W l) (h : Preserves (edges A l) H (pairs A l)) :
    A.card * l ≤ H.card := by
  have r (a) (ha : a ∈ A) (j) (hj : j ≤ l) : Reach (edges A l) (pos a 0) (pos a j) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      exact (ih (by omega)).tail (mem_image.mpr ⟨(a,j),mem_product.mpr ⟨ha,mem_range.mpr hj⟩,rfl⟩)
  rw [← card_range l,← card_product]
  refine card_le_card_of_injOn (fun z => edge z.1 z.2) ?_ ?_
  · intro z hz
    obtain ⟨a,b⟩ := mem_product.mp hz
    have u := h.2 (pos z.1 0,pos z.1 l) (mem_image.mpr ⟨_,a,rfl⟩) (r _ a _ le_rfl)
    have t := trace fit h.1 z.1 u l (xs z.1 l) (ys z.1 l) rfl
    exact (t.2 (constant_score fit a l le_rfl)).2.2 _ (mem_range.mp b)
  · intro x _ y _ eq
    exact Prod.ext (inject eq).1 (inject eq).2

end ReachabilityPreservers.Directions
