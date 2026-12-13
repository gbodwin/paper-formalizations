import OnlineReachabilityPreservers.OrderedUniform

/-! Use equal-size prefixes if most positions are quiet and the lattice
construction if most have returns across a block boundary. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open HalfCrossing Comparison
variable {M g C : ℕ}

theorem alternative (ss : ∀ i, (rows i).Nodup)
    (sm : ∀ i, (mid i).Sublist (rows i)) (sk : ∀ i, (kept i).Sublist (mid i))
    (first : Reserve rows mid h) (second : Reserve mid kept h)
    (base : Base rows kept k) (safe : NoCycle kept g) (budget : 2*h+6 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (long : p ≤ M)
    (cap : mass kept ≤ M) (lower : M ≤ C * mass kept) :
    Cascade.Output n p (h+4) M (2*C*(1152*523)) ∨ Uniform n p (h+4) g M (8*(2*C)^2) := by
  classical
  let W := M/p
  let T (i) := (kept i).toFinset.filter fun x => Cross kept W i x h
  let U (i) := (kept i).toFinset.filter fun x => ¬ Cross kept W i x h
  have nd (i) := ((sk i).trans (sm i)).nodup (ss i)
  have total : (∑ i, (T i).card) + (∑ i, (U i).card) = mass kept := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ =>
      (card_filter_add_card_filter_not ..).trans (List.toFinset_card_of_nodup (nd i))
  by_cases quiet : M ≤ 2*C * ∑ i, (U i).card
  · have free : HalfBridgeFree (Before kept) (h+4) :=
      localOrderAdmissible_of_sublist (half := true) ss (fun i => (sk i).trans (sm i))
        (fun _ le => base.free (by omega))
    exact .inr (uniform nd free base.one safe hp long cap U (fun _ => filter_subset ..) quiet
      (fun _ _ m => (mem_filter.mp m).2))
  have pay : M ≤ 2*C * ∑ i, (T i).card := by
    rw [← total,Nat.mul_add] at lower
    rw [mul_assoc] at quiet ⊢
    omega
  have pos : 0 < W := Nat.div_pos long hp
  have slots : Fintype.card (ListBlockIndex kept W) ≤ 3*p := by
    have bound := blockIndex_card_precise (fun i => (kept i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (nd _)] at bound
    change Fintype.card (ListBlockIndex kept W) ≤ p + mass kept / W at bound
    have h1 : M < p*(W+1) := Nat.lt_mul_div_succ M hp
    have h2 := Nat.le_mul_of_pos_right p pos
    have h3 := (Nat.div_mul_le_self (mass kept) W).trans cap
    have h4 : mass kept / W ≤ 2*p := Nat.le_of_mul_le_mul_right (by
      rw [mul_add,mul_one] at h1
      rw [mul_assoc]
      omega) pos
    omega
  have present := Nat.pos_of_mul_pos_left ((hp.trans_le long).trans_le pay)
  have bound := volume ss sm sk first second base budget hn hp slots T (fun _ => filter_subset ..)
    (fun _ _ m => (mem_filter.mp m).2)
  exact .inl ((Cascade.lattice hn hp present bound).lift (by omega) pay)

end OnlineReachabilityPreservers.OrderedExpansion
