import OnlineReachabilityPreservers.SlenderBlock

/-! Trim along whole paths, paying for the long paths only. The
first block of each path can never contain a returning position. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Slender
open Finset Detour OrderedExpansion AllCrossings
open HalfCrossing (block marked mem_marked)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L : ℕ} {src kept : Fin p → List (Fin n)}

theorem row_bound (base : NarrowBudget.Support src kept (h+4))
    (sub : ∀ i, (kept i).Sublist (src i)) (supply : Ready src kept W h)
    (pos : 0 < L) (i : Fin p) (S : Finset (Fin n))
    (on : ∀ y ∈ S, y ∈ kept i)
    (rich : ∀ y ∈ S, Rich kept D L i y) :
    S.card * D * L * D ≤ ((src i).length/W) * (eligible src W).card := by
  let f (x : Fin n) := block src W i x - 1
  have positive (y) (hy : y ∈ S) : 0 < block src W i y := by
    obtain ⟨_,_,_,_,_,_,_,earlier,_⟩ := supply (on y hy)
    exact (Nat.zero_le _).trans_lt earlier
  have fit (y) (hy : y ∈ S) : f y ∈ range ((src i).length/W) := by
    have high : block src W i y ≤ (src i).length/W :=
      Nat.div_le_div_right (List.idxOf_lt_length_of_mem ((sub i).subset (on y hy))).le
    rw [mem_range]
    have := positive y hy
    unfold f
    omega
  rw [card_eq_sum_card_fiberwise fit, sum_mul, sum_mul, sum_mul]
  refine (sum_le_sum (g := fun _ => (eligible src W).card) ?_).trans (by simp)
  intro j _
  apply block_bound base sub supply pos i _ (fun y m => on y (mem_filter.mp m).1) _
    (fun y m => rich y (mem_filter.mp m).1)
  intro y m u t
  obtain ⟨hy,ey⟩ := mem_filter.mp m
  obtain ⟨hu,eu⟩ := mem_filter.mp t
  have := positive y hy
  have := positive u hu
  unfold f at ey eu
  omega

theorem volume (ss : ∀ i, (src i).Nodup) (base : NarrowBudget.Support src kept (h+4))
    (sub : ∀ i, (kept i).Sublist (src i)) (supply : Ready src kept W h)
    (D L : ℕ) (pos : 0 < L) :
    let A := ∑ i, (kept i).length
    let q := (eligible src W).card
    let b := ∑ i ∈ eligible src W, (src i).length/W
    (A - 2*(q*L+n*D)) * D * L * D ≤ b * q := by
  classical
  intro A q b
  let Q := eligible src W
  let F (i : Q) := kept i
  have mass : A = ∑ i, (F i).length := by
    unfold A
    rw [← sum_subtype Q (fun _ => Iff.rfl) (fun i => (kept i).length)]
    exact (sum_subset (subset_univ Q) fun i _ no =>
      List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr
        fun x m => no (supply.long sub m))).symm
  have nd (i : Q) : (F i).Nodup := (sub _).nodup (ss _)
  have extend {out : Q → List (Fin n)} (incl : ∀ i, (out i).Sublist (F i))
      (P : Fin p → Fin n → Prop) (all : ∀ i x, x ∈ out i → P i x) :=
    advance out (fun i => (incl i).nodup (nd i)) (fun i => i.val) (fun _ _ e => e)
      (fun {_ _ _} e _ _ => Subtype.ext e) (Before kept)
      (fun {j _ _} step => listBefore_of_sublist (paths := F) (cut := out) (nd j) (incl j) step) P all D L
  obtain ⟨mid,part,first,one⟩ := extend (out := F) (fun _ => .refl _) (fun _ _ => True) (by simp)
  obtain ⟨out,inside,second,two⟩ := extend part _ one
  have low : A - 2*(q*L+n*D) ≤ ∑ i, (out i).length := by
    rw [Fintype.card_coe] at first second
    have size : Q.card = q := rfl
    rw [size] at first second
    omega
  refine (Nat.mul_le_mul_right D (Nat.mul_le_mul_right L (Nat.mul_le_mul_right D low))).trans ?_
  change _ ≤ (∑ i ∈ Q, (src i).length/W) * q
  rw [sum_subtype Q (fun _ => Iff.rfl) (fun i => (src i).length/W),
    sum_mul,sum_mul,sum_mul,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have under := (inside i).trans (part i)
  rw [← List.toFinset_card_of_nodup (under.nodup (nd i))]
  exact row_bound base sub supply pos i _ (fun y m => under.subset (List.mem_toFinset.mp m))
    (fun y m => two i y (List.mem_toFinset.mp m))

end OnlineReachabilityPreservers.Slender
