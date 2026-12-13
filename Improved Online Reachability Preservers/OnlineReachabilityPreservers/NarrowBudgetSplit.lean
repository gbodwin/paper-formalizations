import OnlineReachabilityPreservers.NarrowBudgetVolume

/-! A family either has an equal-length witness or satisfies the new
fourth-power bound, up to the cost of the two reserve selections. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset Detour OrderedExpansion RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open HalfCrossing Comparison
variable {M g C : ℕ}

def Small (n p M K : ℕ) :=
  M ≤ K*max n p ∨ M^4 ≤ K^4*(n^2*p^3)

theorem select (ss : ∀ i, (rows i).Nodup)
    (sm : ∀ i, (mid i).Sublist (rows i)) (sk : ∀ i, (kept i).Sublist (mid i))
    (first : Reserve rows mid h) (second : Reserve mid kept h)
    (base : Support rows kept k) (budget : h+4 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (long : p ≤ M)
    (cap : mass kept ≤ M) (lower : M ≤ C * mass kept) :
    Small n p M (2*C*72) ∨ ∃ U : Fin p → Finset (Fin n),
      (∀ i, U i ⊆ (kept i).toFinset) ∧ M ≤ 2*C * (∑ i, (U i).card) ∧
      ∀ i x, x ∈ U i → ¬ Cross kept (M/p) i x h := by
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
  · exact .inr ⟨U,fun _ => filter_subset ..,quiet,fun _ _ m => (mem_filter.mp m).2⟩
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
  have bound := NarrowBudget.volume ss sm sk first second base budget hn hp slots T
    (fun _ => filter_subset ..) (fun _ _ m => (mem_filter.mp m).2)
  left
  by_cases large : 72*max n p ≤ ∑ i, (T i).card
  · right
    calc
      _ ≤ (2*C*(∑ i, (T i).card))^4 := Nat.pow_le_pow_left pay _
      _ = (2*C)^4*(∑ i, (T i).card)^4 := mul_pow ..
      _ ≤ (2*C)^4*(72^4*(n^2*p^3)) := Nat.mul_le_mul_left _ (bound large)
      _ = _ := by ring
  left
  rw [mul_assoc (2*C)]
  exact pay.trans (Nat.mul_le_mul_left _ (le_of_not_ge large))

theorem alternative (ss : ∀ i, (rows i).Nodup)
    (sm : ∀ i, (mid i).Sublist (rows i)) (sk : ∀ i, (kept i).Sublist (mid i))
    (first : Reserve rows mid h) (second : Reserve mid kept h)
    (base : Support rows kept k) (budget : h+4 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (long : p ≤ M)
    (cap : mass kept ≤ M) (lower : M ≤ C * mass kept) :
    Small n p M (2*C*72) ∨ Flat n p (h+4) M (8*(2*C)^2) := by
  rcases NarrowBudget.select ss sm sk first second base budget hn hp long cap lower with low|good
  · exact .inl low
  obtain ⟨U,sub,share,quiet⟩ := good
  have nd (i) := ((sk i).trans (sm i)).nodup (ss i)
  have free : HalfBridgeFree (Before kept) (h+4) :=
    localOrderAdmissible_of_sublist (half := true) ss (fun i => (sk i).trans (sm i))
      (fun _ le => base.free (le.trans budget))
  exact .inr (flat_of_quiet nd free base.one hp long cap U sub share quiet)

theorem Small.linear {R : ℕ} (low : Small n p M C) (hr : 0 < R) (room : p^3 ≤ R^4*n^2) :
    M ≤ C*R*max n p := by
  rcases low with low|low
  · exact low.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hr))
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ ≤ C^4*(n^2*p^3) := low
    _ ≤ C^4*(n^2*(R^4*n^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ room)
    _ = (C*R*n)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (le_max_left ..)) _

end OnlineReachabilityPreservers.NarrowBudget
