import RestorableShortestPaths.CoreOutput

/-!
# Parameter choice for one-round private sampling

The common identifier domain Fin n supplies n. No vertex needs the number
of edges, sources or a diameter bound. Each lower-numbered endpoint uses
one independent draw on its edge. The denominator uses n² as an upper
bound on the edge count. This makes all packet widths public functions
of n and the desired inverse-polynomial failure exponent c.
-/

namespace RestorableShortestPaths.Distributed.Local

open Randomized Isolation

variable {n m c : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}

def drawSize (n c : Nat) := 1 + (6+c)*(n.log2+1)
def baseSize (n c : Nat) := drawSize n c + 2*(n.log2+1) + 1
def distanceSize (n c : Nat) := baseSize n c + (n.log2+1)

def base (n c : Nat) : Int := 2 ^ baseSize n c
abbrev Sample (n c : Nat) := Fin (2 ^ drawSize n c)
abbrev Draws (n m c : Nat) := Fin m → Sample n c

def weight (edge : Fin m → Arc (Fin n)) (a : Draws n m c) : Arc (Fin n) → Int :=
  perturbed (base n c) (numerator edge a)

def Good (G : Graph (Fin n)) (edge : Fin m → Arc (Fin n)) (a : Draws n m c) : Prop :=
  ATW G 1 (base n c) (numerator edge a)

theorem sample_range (n c : Nat) : 2*n^(2*1+4+c) ≤ 2^drawSize n c := by
  unfold drawSize
  rw [Nat.pow_add 2 1,Nat.pow_one,Nat.mul_comm (6+c) _,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)

theorem scale_large (hm : 2*m ≤ n*(n-1)) (c : Nat) :
    2*(m : Int)*(2^drawSize n c : Nat) < base n c := by
  have h : m < 2^(2*(n.log2+1)) := by
    have hmn : m ≤ n*n := (show m ≤ n*(n-1) by omega).trans
      (Nat.mul_le_mul_left n (Nat.sub_le ..))
    rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
    exact Nat.lt_of_le_of_lt hmn (Nat.mul_self_lt_mul_self Nat.lt_log2_self)
  have hs := Nat.mul_lt_mul_of_pos_left h
    (Nat.pow_pos (show 0 < 2 by decide) (n := drawSize n c))
  have ht : 2*m*2^drawSize n c < 2^baseSize n c := by
    rw [baseSize,Nat.pow_succ,Nat.pow_add]
    rw [Nat.mul_comm (2*m),← Nat.mul_assoc,Nat.mul_comm (2^drawSize n c) 2,Nat.mul_assoc]
    omega
  unfold base
  exact_mod_cast ht

theorem small (hn : 2 ≤ n) (c : Nat) : distanceSize n c ≤ (20+2*c)*n.log2 := by
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  unfold distanceSize baseSize drawSize
  nlinarith

theorem fits {π : Scheme (Fin n)} (a : Draws n m c) (hm : 2*m ≤ n*(n-1))
    (hg : Generated G (weight edge a) π) : Fits G (weight edge a) π (distanceSize n c) := by
  intro s x hr
  have hp := (hg.hit hr).shortest
  have hb := scale_large hm c
  have hn : 0 ≤ ((2^drawSize n c : Nat) : Int) := Int.natCast_nonneg _
  have hl (i : Fin m) : -((2^drawSize n c : Nat) : Int) ≤ rawLabel a i ∧
      rawLabel a i ≤ ((2^drawSize n c : Nat) : Int) := by
    unfold rawLabel
    have := (a i).isLt
    omega
  refine ⟨Positive.nonneg (Incidence.positive G edge hn hl hb) hp.walk,?_⟩
  have hdist := List.Nodup.length_le_card hp.simple
  simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Fintype.card_fin] at hdist
  have hlen : ((π s x).length : Int) + 1 ≤ 2^(n.log2+1) := by
    have hn' : (π s x).length + 1 ≤ 2^(n.log2+1) := hdist.trans (Nat.le_of_lt Nat.lt_log2_self)
    exact_mod_cast hn'
  have hbase : 0 < base n c := Int.pow_pos (by decide)
  have hmul := Int.mul_le_mul_of_nonneg_left hlen hbase.le
  have hc := (Incidence.cost_bound edge hn hl hp.simple).2
  rw [Int.mul_assoc] at hb
  rw [Int.mul_add,Int.mul_one] at hmul
  rw [weight,Incidence.int_cost,distanceSize,Int.pow_add]
  change base n c * (π s x).length + cost (Incidence.delta edge (rawLabel a)) (π s x) <
    base n c * 2^(n.log2+1)
  omega

theorem failure_count (h : Presentation G (List.ofFn edge)) (hn : 2 ≤ n)
    (hm : 2*m ≤ n*(n-1)) (c : Nat) :
    let bad := fun a : Draws n m c => ¬ Good G edge a
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^drawSize n c)^m := by
  intro bad _
  classical
  let enc := fun x : Sample n c => (x.val : Int)
  have hi : Function.Injective enc := fun x y h => Fin.ext (by simpa [enc] using h)
  apply le_trans _ (inverse_polynomial_failure (families G edge 1) enc hi hn hm (sample_range n c))
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  by_contra hbad
  exact ha (good_weight_at_scale (scale_large hm c) (BFS.Word.cover h) a hbad)

end RestorableShortestPaths.Distributed.Local
