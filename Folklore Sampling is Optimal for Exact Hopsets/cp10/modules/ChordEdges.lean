import Survival
namespace BH.Source
open Finset
open Classical

def Lattice (p : Point) := (∃ a : ℤ, p.1 = a) ∧ (∃ b : ℤ, p.2 = b)
def Box (R : ℝ) (p : Point) := Lattice p ∧ 0 < p.1 ∧ p.1 ≤ R ∧ 0 < p.2 ∧ p.2 ≤ R

noncomputable def dot (x y : ℕ → ℝ) (j : ℕ) (p : Point) := x j*p.1 + y j*p.2
noncomputable def wv (x y : ℕ → ℝ) (i : ℕ) : Point := (x i,y i)

structure ConvexData (k : ℕ) (r : ℝ) (x y : ℕ → ℝ) : Prop where
  lattice : ∀ j < k+2, Lattice (wv x y j)
  box : ∀ j < k+2, 0 < x j ∧ 0 < y j ∧ x j ≤ r^3 ∧ y j ≤ r^3
  order : ∀ i j, i < j → j < k+2 → y i*x j < x i*y j
  exposed : ∀ i j, i < k+2 → j < k+2 → i ≠ j →
    x i*x j + y i*y j < x i*x i + y i*y i

variable {m k : ℕ} {x y : ℕ → ℝ} {r : ℝ}

theorem adjacent (h : ConvexData k r x y) (i : ℕ) (hi : i < k+1) :
    x (i+1) < x i ∧ y i < y (i+1) := by
  obtain ⟨a,b,_⟩ := h.box i (by omega)
  obtain ⟨c,d,_⟩ := h.box (i+1) (by omega)
  exact order_pair _ _ _ _ a b c d (h.order _ _ (by omega) (by omega))
    (h.exposed _ _ (by omega) (by omega) (by omega))
    (by linarith [h.exposed (i+1) i (by omega) (by omega) (by omega)])

theorem average_chord (h : ConvexData k r x y) :
    (∑ i ∈ range (k+1), chord x y i)/(k+1:ℝ) ≤ 16*r^3/(k+2:ℝ) := by
  have res := proposition6 (k+1) (by omega) r x y
    (fun i hi => h.box _ (by omega))
    (fun i hi => h.order i (i+1) (by omega) (by omega))
    (fun i hi => ⟨h.exposed i (i+1) (by omega) (by omega) (by omega),
      by linarith [h.exposed (i+1) i (by omega) (by omega) (by omega)]⟩)
  push_cast at res
  rw [show (k:ℝ)+1+1 = k+2 by ring] at res
  exact res

theorem turn (h : ConvexData k r x y) (i j t : ℕ) (ij : i < j) (jt : j < t) (ht : t < k+2) :
    x i*x t+y i*y t < x j*x t+y j*y t ∧
    x i*x t+y i*y t < x i*x j+y i*y j := by
  obtain ⟨a,b,_⟩ := h.box i (by omega)
  obtain ⟨c,d,_⟩ := h.box j (by omega)
  obtain ⟨e,f,_⟩ := h.box t ht
  have H := BH.angle_order _ _ _ _ _ _ a c e (h.order _ _ ij (by omega)) (h.order _ _ jt ht)
    (by linarith [h.exposed j i (by omega) (by omega) (by omega)])
    (by linarith [h.exposed j t (by omega) ht (by omega)])
    (by linarith [h.exposed t j ht (by omega) (by omega)])
    (by linarith [h.exposed i j (by omega) (by omega) (by omega)]) b d f
  exact ⟨H.1.1,H.2.1⟩

def allowed (x y : ℕ → ℝ) (t : ℕ) (v : Point) :=
  v = 0 ∨ v = (x (t+1)-x t,y (t+1)-y t)

theorem projection_max (h : ConvexData k r x y) (j t : ℕ) (hj : j < k+2) (ht : t < k+1)
    (v : Point) (hv : allowed x y t v) :
    dot x y j v ≤ dot x y j (choice x y j t) ∧
    (dot x y j v = dot x y j (choice x y j t) → v = choice x y j t) := by
  by_cases lt : t < j
  · have pos : 0 < x j*(x (t+1)-x t)+y j*(y (t+1)-y t) := by
      rcases lt_or_eq_of_le (show t+1 ≤ j by omega) with l|l
      · linarith [(turn h t (t+1) j (by omega) l hj).1]
      subst j
      linarith [h.exposed (t+1) t hj (by omega) (by omega)]
    rcases hv with rfl|rfl
    · simp only [choice,lt,↓reduceIte,dot,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero]
      exact ⟨pos.le,fun he => (pos.ne he).elim⟩
    simp [choice,lt]
  have neg : x j*(x (t+1)-x t)+y j*(y (t+1)-y t) < 0 := by
    rcases lt_or_eq_of_le (le_of_not_gt lt) with l|l
    · linarith [(turn h j t (t+1) l (by omega) (by omega)).2]
    subst j
    linarith [h.exposed t (t+1) hj (by omega) (by omega)]
  rcases hv with rfl|rfl
  · simp [choice,lt]
  simp only [choice,lt,↓reduceIte,dot,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero]
  exact ⟨neg.le,fun he => (neg.ne he).elim⟩

def edge5 (R : ℝ) (x y : ℕ → ℝ) (t : ℕ) (p s : Point) :=
  Box R p ∧ Box R s ∧ allowed x y t (s-p)
def Route5 (R : ℝ) (x y : ℕ → ℝ) (u : ℕ → ℕ) (m : ℕ) (P : ℕ → Point) :=
  (∀ i ≤ m, Box R (P i)) ∧ ∀ i < m, edge5 R x y (u i) (P i) (P (i+1))
def Unique5 (R : ℝ) (x y : ℕ → ℝ) (u : ℕ → ℕ) (m : ℕ) (P : ℕ → Point) :=
  Route5 R x y u m P ∧ ∀ Q, Route5 R x y u m Q → Q 0 = P 0 → Q m = P m →
    ∀ i ≤ m, Q i = P i

theorem unique5 (h : ConvexData k r x y) {R : ℝ} {a : Label} (ha : a.1 < k+2)
    (w : ChSpace m k)
    (P : ℕ → Point) (hp : P = track (chordSteps m k x y w) a)
    (route : Route5 R x y (fun i => indexAt m k i w) m P) :
    Unique5 R x y (fun i => indexAt m k i w) m P := by
  refine ⟨route,?_⟩
  intro Q hq first last
  let D := dot x y a.1
  have step (i : ℕ) (hi : i ∈ range m) :
      D (Q (i+1)) - D (Q i) ≤ D (P (i+1)) - D (P i) ∧
      (D (Q (i+1)) - D (Q i) = D (P (i+1)) - D (P i) →
         Q (i+1) - Q i = P (i+1) - P i) := by
    have eq : P (i+1) - P i = choice x y a.1 (indexAt m k i w) := by
      rw [hp,track_next,add_sub_cancel_left]
      rfl
    have pr := projection_max h _ _ ha (index_bound i w) _ (hq.2 i (mem_range.mp hi)).2.2
    rw [← eq] at pr
    have sub (p s : Point) : dot x y a.1 (p-s) = D p-D s := by
      simp only [D,dot,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [sub,sub] at pr
    exact pr
  have eq (i : ℕ) (hi : i ∈ range m) : Q (i+1) - Q i = P (i+1) - P i := by
    apply (step i hi).2
    by_contra ne
    have lt := sum_lt_sum (s:=range m) (fun j hj => (step j hj).1)
      ⟨i,hi,lt_of_le_of_ne (step i hi).1 ne⟩
    rw [sum_range_sub (fun j => D (Q j)),sum_range_sub (fun j => D (P j)),first,last] at lt
    exact lt_irrefl _ lt
  intro i hi
  induction i with
  | zero => exact first
  | succ i ih =>
    have e := eq i (mem_range.mpr hi)
    rw [ih (by omega)] at e
    exact sub_left_inj.mp e

end BH.Source
