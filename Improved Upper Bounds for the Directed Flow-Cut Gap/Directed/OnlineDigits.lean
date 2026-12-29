import Directed.OnlineLaw
namespace Directed.Online
open Maker Height Adaptive Finset Fair
variable {V X Y : Type} [Fintype V] [LinearOrder V]
  {L : ℚ} {b k : ℕ}

def FitsBits (b : ℕ) : Code X → Prop
  | .emit _ => True
  | .fork q l r => Small b q ∧ FitsBits b l ∧ FitsBits b r

theorem FitsBits.chain {c : Code X} (e : FitsBits b c) {f : X → Code Y}
    (h : ∀ x, FitsBits b (f x)) : FitsBits b (c.bind f) := by
  induction c with
  | emit x => exact h x
  | fork q l r il ir => exact ⟨e.1,il e.2.1,ir e.2.2⟩

def pointBits (n : ℕ) (L : ℚ) := n*(weightBits n L+1)+weightBits n L+1
def branchBits (n : ℕ) (L : ℚ) := max (n^2) (4*pointBits n L+2)

theorem uniform_bits (x : X) (l : List X) (h : l.length ≤ b) :
    FitsBits b (build (fun _ => 1) x l).2 := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simp only [build]
    rw [List.length_cons] at h
    split
    · trivial
    refine ⟨?_,trivial,ih (by omega)⟩
    rw [ones,one_div,add_comm,← Nat.cast_succ]
    apply Small.inv
    simp only [Small,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    have e : b < 2^b := Nat.lt_two_pow_self
    omega

theorem demand_bits (L : ℚ) (P : Finset (Pair V)) (h : P.Nonempty) :
    FitsBits (branchBits (Fintype.card V) L) (demand P h) := by
  unfold demand
  apply uniform_bits
  rw [(sorted P).2.2]
  exact (card_bound P).trans (le_max_left ..)

theorem divide_bits (a : ℚ) (l : List ℚ) (ha : Small k a) (hl : ∀ t ∈ l, Small k t)
    (e : 4*k+2 ≤ b) : FitsBits b (divide a l) := by
  induction l generalizing a with
  | nil => trivial
  | cons t l ih =>
    have ht := hl t (by simp)
    refine ⟨?_,trivial,ih t ht (fun u hu => hl u (by simp [hu]))⟩
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact ((ht.add ha.neg).div ((one k).add ha.neg)).mono (by omega)

theorem sampler_bits (G : V → V → Prop) [DecidableRel G] {u : V → ℚ}
    (a : V) (h : ∀ i, Small (weightBits (Fintype.card V) L) (u i)) (hu : ∀ i, 0 ≤ u i) :
    FitsBits (branchBits (Fintype.card V) L) (sampler u (Program.metric G u a)) := by
  let n := Fintype.card V
  let k := weightBits n L
  have e (i : V) : Small (n*(k+1)) (Program.metric G u a i) := by
    rcases Program.metric_spec G hu a i with eq | ⟨S,_,eq⟩
    · rw [eq]; exact one _
    rw [eq]
    exact (small_sum S u (fun x _ => h x)).mono (Nat.mul_le_mul_right _ (card_le_univ _))
  apply divide_bits _ _ (zero (pointBits n L)) _ (le_max_right ..)
  intro t ht
  rcases mem_union.mp (mem_filter.mp ((mem_sort _).mp ht)).1 with he | he
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (e i).mono (show n*(k+1) ≤ n*(k+1)+k+1 by omega)
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact (e i).add (h i)
end Directed.Online
