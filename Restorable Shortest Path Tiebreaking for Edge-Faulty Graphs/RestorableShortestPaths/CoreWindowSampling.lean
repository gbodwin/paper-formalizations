import RestorableShortestPaths.CoreWindowSizes

/-!
# Sampling the support sets and removing logarithms from the size bound

For parameter r choose the power-of-two denominator d just above rk.
A support of size dk is hit except with probability at most 2^(-k).
The occupancy bound is applied to buckets of d vertices, so the extra k
in the denominator cancels the k from the bucket threshold. If d exceeds
n, no support can qualify and the program takes the empty sample.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Counting Sample

variable {n r d k f M c : Nat} {G : Graph (Fin n)} {ρ : Family (Fin n)}
  {a : Sample.Mask n d} {A : Finset (Fin n)}

def roots (a : Sample.Mask n d) : Finset (Fin n) :=
  if d ≤ n then centers a else ∅

def Suitable (G : Graph (Fin n)) (ρ : Family (Fin n)) (f r k : Nat)
    (a : Sample.Mask n d) : Prop :=
  (roots a).card*r ≤ 2*n ∧ Hits G ρ f (d*k) (roots a)

theorem bucket_total (hd : 0 < d) (hle : d ≤ n) (hr : r*k ≤ d)
    (h : ∀ i < n/d+1, (bucket d n i ∩ centers a).card ≤ k) :
    (centers a).card*r ≤ 2*n := by
  have hu : n ≤ (n/d+1)*d := by
    rw [Nat.add_mul,Nat.one_mul]
    exact (Nat.lt_div_mul_add hd).le
  calc
    _ ≤ (n/d+1)*k*r := Nat.mul_le_mul_right _ (center_size hd hu h)
    _ = (n/d+1)*(r*k) := by ring
    _ ≤ (n/d+1)*d := Nat.mul_le_mul_left _ hr
    _ ≤ _ := by
      have := Nat.div_mul_le_self n d
      rw [Nat.add_mul,Nat.one_mul]
      omega

theorem support_tail (G : Graph (Fin n)) (ρ : Family (Fin n)) (f : Nat)
    (hd : 2 ≤ d) (hk : 0 < k) (hr : r*k ≤ d) :
    let bad := fun a : Sample.Mask n d => ¬ Suitable G ρ f r k a
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card*2^k ≤ (n/d+1+n*n)*d^n := by
  intro bad _
  classical
  let supports := fun p : Arc (Fin n) => support G ρ f p.2 p.1
  let large := Finset.univ.filter fun p : Arc (Fin n) => d*k ≤ (supports p).card
  let bins := (Finset.range (n/d+1)).biUnion (fun i => overloaded d k (bucket d n i))
  let missed := large.biUnion (fun p => deficient d 0 (supports p))
  have hsub : Finset.univ.filter bad ⊆ bins ∪ missed := by
    intro a ha
    by_contra hx
    apply (Finset.mem_filter.mp ha).2
    unfold Suitable roots
    by_cases hle : d ≤ n
    · rw [ite_eq_left hle]
      constructor
      · apply bucket_total (by omega) hle hr
        intro i hi
        by_contra! hh
        exact hx (Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
          ⟨i,Finset.mem_range.mpr hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩)))
      · intro t x hl
        by_contra hh
        have he : supports (x,t) ∩ centers a = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro z hz
          obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hz
          exact hh ⟨z,h₂,h₁⟩
        exact hx (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
          ⟨(x,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he];simp⟩⟩)))
    · rw [ite_eq_right hle]
      refine ⟨by simp,?_⟩
      intro t x hl
      have hsmall : (support G ρ f t x).card ≤ n := by simpa using (support G ρ f t x).card_le_univ
      exact (hle ((Nat.le_mul_of_pos_right d hk).trans (hl.trans hsmall))).elim
  have hb : bins.card*2^k ≤ (n/d+1)*d^n := by
    simpa only [Finset.card_range,bins] using union_bound (Finset.range (n/d+1))
      (fun i => overloaded d k (bucket d n i))
      (fun i _ => load_tail (bucket_size (show 0 < d by omega) n i) k)
  have hm : missed.card*2^k ≤ n*n*d^n := by
    have hh : large.card ≤ n*n := by simpa [Arc] using large.card_le_univ
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ hh)
    apply union_bound
    intro p hp
    have hl : d*k ≤ (supports p).card := (Finset.mem_filter.mp hp).2
    simpa using deficient_tail (f := 0) (k := k) hd
      (show (0+1)*(d*k) ≤ (supports p).card by simpa using hl)
  apply (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))).trans
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add hb hm

def denom (r k : Nat) := 2^((r*k).log2+1)
def radius (r k : Nat) := denom r k*k

theorem denom_range (hr : 0 < r) (hk : 0 < k) :
    2 ≤ denom r k ∧ r*k ≤ denom r k ∧ denom r k ≤ 2*r*k := by
  have hm := Nat.mul_pos hr hk
  have hl : r*k < denom r k := Nat.lt_log2_self
  refine ⟨by omega,hl.le,?_⟩
  rw [denom,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le hm.ne')

theorem radius_range (hr : 0 < r) (hk : 0 < k) :
    0 < radius r k ∧ radius r k ≤ 2*r*k^2 := by
  obtain ⟨hd,_,hu⟩ := denom_range hr hk
  exact ⟨Nat.mul_pos (by omega) hk,
    (Nat.mul_le_mul_right _ hu).trans (le_of_eq (by ring))⟩

theorem support_failure (G : Graph (Fin n)) (ρ : Family (Fin n)) (f c : Nat)
    (hn : 2 ≤ n) (hr : 0 < r) :
    let k := blocks n c
    let d := denom r k
    let bad := fun a : Sample.Mask n d => ¬ Suitable G ρ f r k a
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card*n^(c+1) ≤ d^n := by
  intro k d bad hd
  have hk : 0 < k := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨hl,ht,_⟩ := denom_range hr hk
  have hh := @support_tail n r d k G ρ f hl hk ht hd
  let z := n/d+1+n*n
  have hz : 0 < z := Nat.add_pos_left (Nat.succ_pos _) _
  have hz' : z ≤ n^3 := by
    have hle := Nat.div_le_self n d
    have h₁ : n+1 ≤ n*n := by nlinarith
    have h₂ := Nat.mul_le_mul_left (n*n) hn
    unfold z
    nlinarith
  have hz'' : z*n^(c+1) ≤ 2^k := by
    apply (Nat.mul_le_mul_right _ hz').trans
    rw [← Nat.pow_add,show 3+(c+1) = c+4 by omega]
    unfold k blocks
    rw [Nat.mul_comm (c+4),Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
  apply Nat.le_of_mul_le_mul_left _ hz
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ hz'').trans hh

end RestorableShortestPaths.Distributed.Truncated
