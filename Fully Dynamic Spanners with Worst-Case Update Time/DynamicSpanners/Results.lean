import DynamicSpanners.Three
namespace DynamicSpanners.Plan
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Degree bounds on every graph actually passed to a partial or final instance. -/
def Local (W : ℕ) : (p : Plan) → State V p → Prop
  | base _, g => Degree g W
  | layer _ _ _ r, (gs,w) => (∀ g ∈ gs, Degree g W) ∧ r.Local W w

theorem local_of_valid {W D : ℕ} {p : Plan} {q : State V p} (bound : p.Bounded W D)
    (v : p.Valid q) (a : Degree (p.input q) D) : p.Local W q := by
  induction p generalizing D with
  | base => exact fun x => (a x).trans bound
  | layer s t d r ih =>
    obtain ⟨gs,w⟩ := q
    obtain ⟨cap,b⟩ := bound
    obtain ⟨pack,len,ok,eq⟩ := v
    refine ⟨?_,ih b ok ?_⟩
    · clear a eq len
      induction gs with
      | nil => simp
      | cons g gs h =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact fun x => (pack.1 x).trans cap
        · exact h pack.2.2 y mem
    · rw [eq,← len]; exact remnant_degree d gs

/-- Explicit simultaneous performance predicate for the entire output stream. -/
def Run (m b : Mode) (x W F Z : ℕ) (xs : List V) (p : Plan) (q : State V p) :
    List (Graph V) → Prop
  | [] => True
  | g :: gs =>
    let w := p.update q g
    p.input w = g ∧ p.Local W w ∧ p.traffic q w ≤ F * edits (p.input q) g ∧
    Spanner m.k g (p.output m b (seed x xs) w) ∧
    (p.output m b (seed x xs) w).card ≤ Z ∧
    Run m b x W F Z xs p w gs

def Guarantee (m b : Mode) (x a W F Z : ℕ) (p : Plan) (gs : List (Graph V)) : Prop :=
  let T := tapes V (x * (Fintype.card V + 1))
  Fintype.card V ^ a * (bad T fun xs => Run m b x W F Z xs p p.start gs).card ≤ T.card

theorem guarantee {p : Plan} {m b : Mode} (mb : b.k ≤ m.k) {x a W F Z : ℕ}
    {gs : List (Graph V)} (fit : p.Fits (Fintype.card V))
    (bound : p.Bounded W (Fintype.card V)) (f : p.factor ≤ F)
    (z : p.budget m b (Fintype.card V) (draws (Fintype.card V) x) ≤ Z)
    (accuracy : Fintype.card V ^ a * (gs.length * (p.views * Fintype.card V)) ≤ 2^x) :
    p.Guarantee m b x a W F Z gs := by
  have ok (xs : List V) (q : State V p) (us : List (Graph V)) (h : Success m b x xs p q us) :
      Run m b x W F Z xs p q us := by
    induction us generalizing q with
    | nil => trivial
    | cons g us ih =>
      obtain ⟨v,e,t,s,size,r⟩ := h
      exact ⟨e,local_of_valid bound v (fun _ => card_le_univ _),
        t.trans (Nat.mul_le_mul_right _ f),s,size.trans z,ih _ r⟩
  apply le_trans _ (high_probability m b mb fit x a gs accuracy)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro xs e
  classical
  unfold bad at *
  exact mem_filter.mpr ⟨(mem_filter.mp e).1, fun h => (mem_filter.mp e).2 (ok xs _ _ h)⟩

/-- The graph, size, and update propagation part of Theorem 4.2. W = 2 q³ h.
One may take q = ceil(n^(1/4)), h ≍ sqrt(log n), l ≍ log₂ log₂ n. -/
theorem theorem42_finite {q h x a l : ℕ} (gs : List (Graph V))
    (nq : Fintype.card V ≤ q^4) (xh : x ≤ h^2) (hq : h ≤ q) (hp : 2 ≤ h)
    (depth : q ≤ 2^(2^l))
    (accuracy : Fintype.card V ^ a * (gs.length * ((l*q+1)*Fintype.card V)) ≤ 2^x) :
    (three q (q^2*h) 2 l).Guarantee .three .three x a (2*q^3*h) (2*4^l)
      ((3*l+4)*(q^2*h)*Fintype.card V) gs := by
  have cap : Fintype.card V * 2 ≤ q*q*(q^2*h) := by
    exact (Nat.mul_le_mul nq hp).trans (le_of_eq (by ring))
  obtain ⟨fit,bound⟩ := three_fit (by decide : 0 < 2) depth cap
  obtain ⟨z,v,f⟩ := three_budget nq xh hq hp 2 l
  rw [show 2*q^3*h = 2*q*(q^2*h) by ring]
  exact guarantee le_rfl fit bound (Nat.le_of_succ_le f) z
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v))).trans accuracy)

/-- The finite form of the 5-spanner base case uses a cube root threshold. -/
theorem corollary37_finite {q h x a : ℕ} (gs : List (Graph V))
    (nq : Fintype.card V ≤ q^3) (xh : x ≤ h^3) (hq : h ≤ q) (hp : 1 ≤ h)
    (accuracy : Fintype.card V ^ a * (gs.length * Fintype.card V) ≤ 2^x) :
    (base (q*h^2)).Guarantee .five .five x a (Fintype.card V) 1 (6*q^4*h^2) gs := by
  let n := Fintype.card V
  let d := q*h^2
  have qp : 0 < q := by omega
  have dp : 0 < d := Nat.mul_pos qp (Nat.pow_pos hp)
  have small : draws n x d ≤ 2*q^2*h := by
    have r : n / (d+1) * d ≤ n := (Nat.mul_le_mul_left _ (Nat.le_succ d)).trans
      (Nat.div_mul_le_self ..)
    have left : x * (n/(d+1)) ≤ q^2*h := by
      apply Nat.le_of_mul_le_mul_right _ dp
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul xh (r.trans nq)).trans (le_of_eq (by unfold d; ring))
    have right : x ≤ q^2*h := xh.trans (by
      rw [show h^3 = h^2*h by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _))
    unfold draws block
    rw [Nat.mul_succ, Nat.mul_assoc 2]; omega
  refine guarantee le_rfl trivial le_rfl le_rfl ?_ (by rw [views,Nat.one_mul]; exact accuracy)
  change n + draws n x d * draws n x d + n*d ≤ _
  have ns : n ≤ q^4*h^2 := nq.trans ((Nat.pow_le_pow_right qp (by decide : 3 ≤ 4)).trans
    (by simpa using Nat.mul_le_mul_left (q^4) (show 1 ≤ h^2 from Nat.pow_pos hp)))
  exact (Nat.add_le_add (Nat.add_le_add ns (Nat.mul_le_mul small small))
    (Nat.mul_le_mul_right d nq)).trans (le_of_eq (by unfold d; ring))

end DynamicSpanners.Plan
