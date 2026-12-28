import RestorableShortestPaths.CoreLemma36
import RestorableShortestPaths.CoreSpanner

/-!
# Private center sampling by exact finite counting

Each vertex selects itself when its independent uniform d-way draw is
zero. We prove two tails directly on the product space. A set of dk
vertices is missed with probability at most 2^(-k). A set of at most d
vertices contains more than k centers with probability at most 2^(-k).
Both estimates apply to arbitrary fixed vertex subsets.
-/

namespace RestorableShortestPaths.Distributed.Sample

variable {n d k : Nat} {A N : Finset (Fin n)}

abbrev Mask (n d : Nat) := Fin n → Fin d

def centers (a : Mask n d) : Finset (Fin n) :=
  Finset.univ.filter fun x => (a x).val = 0

@[simp] theorem mem_centers {a : Mask n d} {x : Fin n} :
    x ∈ centers a ↔ (a x).val = 0 := by simp [centers]

def allIn (d : Nat) (A : Finset (Fin n)) : Finset (Mask n d) :=
  Finset.univ.filter (fun a => A ⊆ centers a)

def misses (d : Nat) (A : Finset (Fin n)) : Finset (Mask n d) :=
  Finset.univ.filter (fun a => Disjoint A (centers a))

theorem allIn_bound (A : Finset (Fin n)) (d : Nat) :
    (allIn d A).card ≤ d^(n-A.card) := by
  let f : Mask n d → (↥(Aᶜ) → Fin d) := fun a x => a x.val
  have hi : Set.InjOn f ↑(allIn d A) := by
    intro a ha b hb he
    funext x
    by_cases hx : x ∈ A
    · have h₁ := mem_centers.mp ((Finset.mem_filter.mp ha).2 hx)
      have h₂ := mem_centers.mp ((Finset.mem_filter.mp hb).2 hx)
      exact Fin.ext (h₁.trans h₂.symm)
    · exact congrFun he ⟨x,Finset.mem_compl.mpr hx⟩
  have h := Finset.card_le_card_of_injOn (s := allIn d A) (t := Finset.univ) f
    (fun a _ => Finset.mem_univ _) hi
  simpa [Fintype.card_fun,Finset.card_compl] using h

theorem misses_bound (A : Finset (Fin n)) (hd : 2 ≤ d) :
    (misses d A).card ≤ (d-1)^A.card * d^(n-A.card) := by
  let clip (x : Fin d) : Fin (d-1) := ⟨(x.val-1) % (d-1),Nat.mod_lt _ (by omega)⟩
  let f : Mask n d → (↥A → Fin (d-1)) × (↥(Aᶜ) → Fin d) :=
    fun a => (fun x => clip (a x.val),fun x => a x.val)
  have hi : Set.InjOn f ↑(misses d A) := by
    intro a ha b hb he
    funext x
    by_cases hx : x ∈ A
    · have h₁ : (a x).val ≠ 0 := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp ha).2 hx (mem_centers.mpr h)
      have h₂ : (b x).val ≠ 0 := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp hb).2 hx (mem_centers.mpr h)
      have hclip : clip (a x) = clip (b x) := congrFun (congrArg Prod.fst he) ⟨x,hx⟩
      have hv := congrArg Fin.val hclip
      simp only [clip,Nat.mod_eq_of_lt (show (a x).val-1 < d-1 by omega),
        Nat.mod_eq_of_lt (show (b x).val-1 < d-1 by omega)] at hv
      exact Fin.ext (by omega)
    · exact congrFun (congrArg Prod.snd he) ⟨x,Finset.mem_compl.mpr hx⟩
  have h := Finset.card_le_card_of_injOn (s := misses d A) (t := Finset.univ) f
    (fun a _ => Finset.mem_univ _) hi
  simpa [Fintype.card_fun,Finset.card_compl] using h

private theorem binomial_lower (x k : Nat) :
    x^(k+1) + (k+1)*x^k ≤ (x+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ (x+1) (k+1)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (x+1) ih)
    rw [Nat.pow_succ x (k+1),Nat.pow_succ x k]
    nlinarith [Nat.zero_le ((k+1)*x^k)]

theorem double_block (hd : 2 ≤ d) : 2*(d-1)^d ≤ d^d := by
  have h := binomial_lower (d-1) (d-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  have h₁ : (d-1)^d ≤ d * (d-1)^(d-1) := by
    calc
      _ = (d-1)^(d-1+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (d-1)*(d-1)^(d-1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  omega

theorem miss_tail (hd : 2 ≤ d) (hA : A.card = d*k) :
    (misses d A).card * 2^k ≤ d^n := by
  have h := Nat.pow_le_pow_left (double_block hd) k
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← hA] at h
  have hl : A.card ≤ n := by simpa using A.card_le_univ
  calc
    _ ≤ (d-1)^A.card * d^(n-A.card) * 2^k := Nat.mul_le_mul_right _ (misses_bound A hd)
    _ = 2^k * (d-1)^A.card * d^(n-A.card) := by ring
    _ ≤ d^A.card * d^(n-A.card) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [← Nat.pow_add,Nat.add_sub_of_le hl]

private theorem factorial_growth (k : Nat) : 2^k ≤ (k+1).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm,Nat.factorial_succ (k+1)]
    exact Nat.mul_le_mul (by omega) ih

def overloaded (d k : Nat) (N : Finset (Fin n)) : Finset (Mask n d) :=
  Finset.univ.filter fun a => k < (N ∩ centers a).card

theorem load_tail (hN : N.card ≤ d) (k : Nat) :
    (overloaded d k N).card * 2^k ≤ d^n := by
  by_cases hk : k < N.card
  · let B := N.powersetCard (k+1)
    have hsub : overloaded d k N ⊆ B.biUnion (allIn d) := by
      intro a ha
      have hh : k+1 ≤ (N ∩ centers a).card := (Finset.mem_filter.mp ha).2
      obtain ⟨A,hA,hl⟩ := Finset.exists_subset_card_eq hh
      exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_powersetCard.mpr
        ⟨hA.trans Finset.inter_subset_left,hl⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hA.trans Finset.inter_subset_right⟩⟩
    have hc : (overloaded d k N).card ≤ N.card.choose (k+1) * d^(n-(k+1)) := by
      apply (Finset.card_le_card hsub).trans
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _A ∈ B, d^(n-(k+1)) := Finset.sum_le_sum fun A hA => by
          simpa only [(Finset.mem_powersetCard.mp hA).2] using allIn_bound A d
        _ = _ := by simp [B,Finset.card_powersetCard]
    have hpow := (Nat.descFactorial_le_pow N.card (k+1)).trans (Nat.pow_le_pow_left hN _)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hpow
    have hl : N.card ≤ n := by simpa using N.card_le_univ
    calc
      _ ≤ N.card.choose (k+1) * d^(n-(k+1)) * (k+1).factorial :=
        Nat.mul_le_mul hc (factorial_growth k)
      _ = ((k+1).factorial * N.card.choose (k+1)) * d^(n-(k+1)) := by ring
      _ ≤ d^(k+1)*d^(n-(k+1)) := Nat.mul_le_mul_right _ hpow
      _ = _ := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  · have he : overloaded d k N = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      exact hk ((Finset.mem_filter.mp ha).2.trans_le (Finset.card_le_card Finset.inter_subset_left))
    simp [he]

end RestorableShortestPaths.Distributed.Sample
