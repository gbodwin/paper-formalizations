import Mathlib.Tactic.Ring
import LocalError.Graph
import Mathlib.Data.Fintype.Pi

namespace LocalError.Bernoulli
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}

def roots (B : Finset (Fin t)) (f : V → Fin t) : Finset V :=
  univ.filter (fun v => f v ∈ B)

def accepts (V : Type) [Fintype V] [DecidableEq V] (B : Finset (Fin t)) (cap : ℕ) :=
  (univ : Finset (V → Fin t)).filter (fun f => (roots B f).card ≤ cap)

theorem count (A : Finset V) (B : Finset (Fin t)) :
    ((univ : Finset (V → Fin t)).filter (fun f => A ⊆ roots B f)).card =
    B.card^A.card * t^(Fintype.card V - A.card) := by
  let T := fun v => if v ∈ A then B else univ
  have he : ((univ : Finset (V → Fin t)).filter (fun f => A ⊆ roots B f)) =
      Fintype.piFinset (δ := fun _ => Fin t) T := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ A
      · simpa [T,hv] using (mem_filter.mp (h hv)).2
      · simp [T,hv]
    · intro h v hv
      exact mem_filter.mpr ⟨mem_univ _,by simpa [T,hv] using h v⟩
  rw [he,Fintype.card_piFinset,← prod_mul_prod_compl A]
  have h1 : (∏ v ∈ A, (T v).card) = ∏ _v ∈ A, B.card :=
    prod_congr rfl (fun v hv => by simp [T,hv])
  have h2 : (∏ v ∈ Aᶜ, (T v).card) = ∏ _v ∈ Aᶜ, t :=
    prod_congr rfl (fun v hv => by simp [T,mem_compl.mp hv])
  rw [h1,h2,prod_const,prod_const,card_compl]

theorem mean (B : Finset (Fin t)) (hn : 0 < Fintype.card V) :
    (∑ f : V → Fin t, (roots B f).card) * t =
    Fintype.card V * B.card * t^Fintype.card V := by
  have hv (v : V) :
      (∑ f : V → Fin t, if f v ∈ B then 1 else 0 : ℕ) =
      B.card * t^(Fintype.card V - 1) := by
    rw [← card_filter]
    simpa [roots] using count {v} B
  simp only [roots,card_filter]
  rw [sum_comm]
  simp_rw [hv]
  rw [sum_const,card_univ,smul_eq_mul,Nat.mul_assoc, Nat.mul_assoc,
      ← pow_succ,Nat.sub_add_cancel hn,Nat.mul_assoc]

private theorem missBound (t k a : ℕ) (hk : k ≤ t) :
    (t-k)^a * (t+k*a) ≤ t^a*t := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he : (t-k) * (t+k*(a+1)) ≤ t * (t+k*a) := by
      have hu : t-k+k = t := Nat.sub_add_cancel hk
      calc
        _ ≤ (t-k+k) * (t+k*a) := by nlinarith [Nat.mul_le_mul_right k (Nat.sub_le t k),Nat.zero_le (k*k*a)]
        _ = _ := by rw [hu]
    rw [pow_succ,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ he).trans (by
      rw [← mul_assoc,mul_right_comm,mul_assoc (t^a),mul_comm t t,← mul_assoc]
      exact Nat.mul_le_mul_right _ ih)

theorem clipped (t k : ℕ) : ∃ B : Finset (Fin t), B.card = min k t := by
  exact exists_subset_card_eq (s := (univ : Finset (Fin t))) (n := min k t) (by simp)
    |>.imp (fun _ h => h.2)


theorem accepted (B : Finset (Fin t)) (b k : ℕ)
    (hn : 0 < Fintype.card V) (ht : Fintype.card V ≤ b*t)
    (hk : 0 < k) (hb : B.card ≤ k) :
    t^Fintype.card V ≤ 2*(accepts V B (2*k*b)).card := by
  let Bad := (univ : Finset (V → Fin t)).filter (fun f => ¬ (roots B f).card ≤ 2*k*b)
  have ht' : 0 < t := Nat.pos_of_mul_pos_left (hn.trans_le ht)
  have hbp : 0 < b := Nat.pos_of_mul_pos_right (hn.trans_le ht)
  have hsum : Bad.card * (2*k*b) ≤ ∑ f : V → Fin t, (roots B f).card := by
    have h := sum_le_sum (s := Bad) (fun f hf => (not_le.mp (mem_filter.mp hf).2).le)
    simpa using h.trans (sum_le_sum_of_subset (subset_univ _))
  have hh : Bad.card * 2 ≤ t^Fintype.card V := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k*b*t by positivity)
    calc
      _ = Bad.card * (2*k*b) * t := by ring
      _ ≤ _ := Nat.mul_le_mul_right t hsum
      _ = _ := mean B hn
      _ ≤ (b*t)*k*t^Fintype.card V := Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hb)
      _ = _ := by ring
  have he : (accepts V B (2*k*b)).card + Bad.card = t^Fintype.card V := by
    unfold accepts Bad
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fun,Fintype.card_fin]
  omega

theorem miss {k : ℕ} (B : Finset (Fin t)) (hb : B.card = min k t) (A : Finset V)
    (ht : 0 < t) (ha : 768*t ≤ k*A.card) :
    768*((univ : Finset (V → Fin t)).filter (fun f => Disjoint A (roots B f))).card ≤
    t^Fintype.card V := by
  have he : ((univ : Finset (V → Fin t)).filter (fun f => Disjoint A (roots B f))) =
      ((univ : Finset (V → Fin t)).filter (fun f => A ⊆ roots Bᶜ f)) := by
    ext f
    simp [Finset.disjoint_left,Finset.subset_iff,roots]
  rw [he,count,card_compl,Fintype.card_fin,hb]
  have h1 : 0 < A.card := Nat.pos_of_mul_pos_left ((show 0 < 768*t by positivity).trans_le ha)
  rcases le_total t k with h|h
  · simp [min_eq_right h,zero_pow h1.ne']
  rw [min_eq_left h,← mul_assoc]
  have h2 : 768*(t-k)^A.card ≤ t^A.card := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [mul_comm 768, mul_assoc]
    exact (Nat.mul_le_mul_left _ (ha.trans (Nat.le_add_left _ _))).trans (missBound t k _ h)
  exact (Nat.mul_le_mul_right _ h2).trans (by
    rw [mul_comm,Nat.pow_sub_mul_pow t (card_le_univ A)])

theorem sample (V : Type) [Fintype V] [DecidableEq V] (b c t : ℕ)
    (hn : 0 < Fintype.card V) (ht : Fintype.card V ≤ b*t) (hc : 0 < c) :
    ∃ (B : Finset (Fin t)) (S : Finset (V → Fin t)), B.card = min (768*c) t ∧
      S = accepts V B (1536*c*b) ∧ S.Nonempty ∧
      (∀ f ∈ S, (roots B f).card ≤ 1536*c*b) ∧
      ∀ A : Finset V, ∃ X ⊆ S, 384*X.card ≤ S.card ∧
        ∀ f ∈ S, f ∉ X → t ≤ c*A.card → ∃ v ∈ roots B f, v ∈ A := by
  obtain ⟨B,hb⟩ := clipped t (768*c)
  let S := accepts V B (1536*c*b)
  have hp : 0 < t := Nat.pos_of_mul_pos_left (hn.trans_le ht)
  have h := accepted B b (768*c) hn ht (by positivity) (hb.le.trans (min_le_left _ _))
  rw [show 2*(768*c)*b = 1536*c*b by ring] at h
  change t^Fintype.card V ≤ 2*S.card at h
  refine ⟨B,S,hb,rfl,card_pos.mp (by have := Nat.pow_pos (n := Fintype.card V) hp; omega),
    fun _ hf => (mem_filter.mp hf).2,?_⟩
  intro A
  by_cases ha : t ≤ c*A.card
  · let X := S.filter (fun f => Disjoint A (roots B f))
    refine ⟨X,filter_subset _ _,?_,?_⟩
    · have h1 := miss B hb A hp (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ha)
      have h2 := Nat.mul_le_mul_left 768 (card_le_card
        (filter_subset_filter (fun f => Disjoint A (roots B f)) (subset_univ S)))
      unfold X
      omega
    · intro f hf hx _
      by_contra hno
      exact hx (mem_filter.mpr ⟨hf,disjoint_left.mpr (fun v ha' hv => hno ⟨v,hv,ha'⟩)⟩)
  · exact ⟨∅,empty_subset _,by simp,fun _ _ _ h' => (ha h').elim⟩
end LocalError.Bernoulli
