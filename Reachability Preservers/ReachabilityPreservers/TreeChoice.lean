import ReachabilityPreservers.PrefixTree
namespace ReachabilityPreservers.MDGC
open Finset
variable {V : Type*} [LinearOrder V] {h : ℕ} {t : Tree V} {G A : Graph V} {r : V}

structure Pick (V : Type*) where
  edges : Graph V
  labels : Finset (Label V)

def skip : Pick V := ⟨∅,∅⟩
def merge (a b : Pick V) : Pick V := ⟨a.edges ∪ b.edges,a.labels ∪ b.labels⟩
def buy (E : Graph V) (a : Pick V) : Pick V := ⟨E ∪ a.edges,a.labels⟩

def Realized (G : Graph V) (r : V) (A : Graph V) (p : Pick V) :=
  p.edges ⊆ G ∧ ∀ g ∈ p.labels, links (A ∪ p.edges) r g

omit [LinearOrder V] in
theorem extend {g : Label V} (l : links A r g) (sub : A ⊆ G) : links G r g := by
  unfold links at *
  by_cases b : g.1 = true <;> simp only [b,↓reduceIte] at * <;> exact liftReach sub l

variable {I : Type*} (S : Finset I) (key : I → Label V) (c : ℚ)

def gain (w : I → ℚ) (p : Pick V) :=
  ∑ i ∈ S, if key i ∈ p.labels then w i else 0

def score (w : I → ℚ) (p : Pick V) := gain S key w p - c*p.edges.card

def value (w : I → ℚ) (t : Tree V) := (∑ i ∈ S, w i*hit (key i) t) - c*cost t

def choose (w : I → ℚ) : Tree V → Pick V
  | .nil => skip
  | .leaf g => ⟨∅,{g}⟩
  | .gate E _ a =>
    let p := buy E (choose w a)
    if 0 ≤ score S key c w p then p else skip
  | .fork a b =>
    let p := choose (fun i => w i*(1-hit (key i) b)) a
    let q := choose (fun i => if key i ∈ p.labels then 0 else w i) b
    merge p q

theorem valid_choice (ok : Sound G r A t) (w : I → ℚ) :
    Realized G r A (choose S key c w t) := by
  induction t generalizing A w with
  | nil => simp [choose,skip,Realized]
  | leaf g =>
    simp only [choose,Realized,empty_subset,union_empty,mem_singleton,forall_eq, true_and]
    exact ok
  | gate E q a ih =>
    have u := ih ok.2 w
    rw [choose]
    split
    · refine ⟨union_subset ok.1 u.1,fun g m => ?_⟩
      simpa only [buy,union_assoc] using u.2 g m
    simp [skip,Realized]
  | fork a b ia ib =>
    rw [choose]
    refine ⟨union_subset (ia ok.1 _).1 (ib ok.2 _).1,fun g m => ?_⟩
    rcases mem_union.mp m with l|l
    · exact extend ((ia ok.1 _).2 g l) (union_subset_union (by rfl) subset_union_left)
    exact extend ((ib ok.2 _).2 g l) (union_subset_union (by rfl) subset_union_right)

theorem price (hc : 0 ≤ c) (A B : Graph V) :
    c*((A ∪ B).card : ℚ) ≤ c*A.card+c*B.card := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le A B) hc

theorem fork_value (hc : 0 ≤ c) (w : I → ℚ) (p q : Pick V) (b : Tree V) :
    score S key c (fun i => w i*(1-hit (key i) b)) p +
      (∑ i ∈ S, w i*hit (key i) b) + score S key c (fun i =>
        if key i ∈ p.labels then 0 else w i) q -
      (∑ i ∈ S, (if key i ∈ p.labels then 0 else w i)*hit (key i) b) ≤
      score S key c w (merge p q) := by
  have e : gain S key (fun i => w i*(1-hit (key i) b)) p +
      (∑ i ∈ S, w i*hit (key i) b) + gain S key (fun i =>
        if key i ∈ p.labels then 0 else w i) q =
      gain S key w (merge p q) +
      (∑ i ∈ S, (if key i ∈ p.labels then 0 else w i)*hit (key i) b) := by
    unfold gain
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases m : key i ∈ p.labels <;> simp [m,merge] <;> ring
  unfold score
  have u : c*((merge p q).edges.card : ℚ) ≤ c*p.edges.card+c*q.edges.card :=
    price c hc _ _
  linarith

theorem earned (ok : Valid h t) (hc : 0 ≤ c) (w : I → ℚ) :
    value S key c w t ≤ score S key c w (choose S key c w t) := by
  induction t generalizing h w with
  | nil => simp [value,choose,score,cost,gain,hit,skip]
  | leaf g =>
    simp only [value,choose,score,cost,gain,hit,card_empty,Nat.cast_zero,mul_zero,sub_zero]
    apply sum_le_sum
    intro i _
    by_cases eq : key i = g <;> simp [eq]
  | gate E q a ih =>
    cases h with
    | zero => exact (show False from ok).elim
    | succ h =>
      obtain ⟨l,u,y⟩ := ok
      let p := choose S key c w a
      have eq : value S key c w (.gate E q a) =
          q*(value S key c w a-c*E.card) := by
        simp only [value,hit,cost,show ∀ i, w i*(q*hit (key i) a) =
          q*(w i*hit (key i) a) from fun i => by ring,← mul_sum]
        ring
      have z : value S key c w a-c*E.card ≤ score S key c w (buy E p) := by
        have v : value S key c w a ≤ score S key c w p := ih y w
        unfold score at *
        change _ ≤ gain S key w p - c*↑(E ∪ p.edges).card
        linarith [price c hc E p.edges]
      rw [eq,choose]
      apply (mul_le_mul_of_nonneg_left z l).trans
      split
      next s => exact mul_le_of_le_one_left s u
      next s =>
        have a : score S key c w (buy E p) ≤ 0 := le_of_not_ge s
        apply (mul_nonpos_of_nonneg_of_nonpos l a).trans
        simp [score,gain,skip]
  | fork a b ia ib =>
    let v := fun i => w i*(1-hit (key i) b)
    let p := choose S key c v a
    let z := fun i => if key i ∈ p.labels then 0 else w i
    let q := choose S key c z b
    have l : value S key c v a ≤ score S key c v p := ia ok.1 v
    have u : value S key c z b ≤ score S key c z q := ib ok.2 z
    have eq : value S key c w (.fork a b) = value S key c v a + value S key c w b := by
      unfold value
      rw [cost, mul_add]
      have e : (∑ i ∈ S, w i*hit (key i) (.fork a b)) =
          (∑ i ∈ S, v i*hit (key i) a)+(∑ i ∈ S, w i*hit (key i) b) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [hit]; unfold v; ring
      rw [e];ring
    rw [eq]
    change _ ≤ score S key c w (merge p q)
    apply le_trans _ (fork_value S key c hc w p q b)
    unfold value at *
    unfold v z at *
    linarith
end ReachabilityPreservers.MDGC
