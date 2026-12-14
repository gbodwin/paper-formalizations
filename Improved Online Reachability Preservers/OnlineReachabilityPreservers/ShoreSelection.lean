import OnlineReachabilityPreservers.ShoreSplit

/-! Restrict the incidences twice. Every retained position still has
the same reference distances, measured before either restriction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W b M r : ℕ} {src rows out : Family n p} {L R : Plan n p} {S : Keys n p}

theorem Cover.restrict (ok : Cover src rows W L R S) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (out i).Sublist (rows i)) : Cover src out W L R S :=
  fun {i _ _} step => ok (listBefore_of_sublist (ss i) (sub i) step)

theorem select (ss : ∀ i, (rows i).Nodup)
    (fit : ∀ i, ∀ x ∈ rows i, Fits src W i x (L i x) (R i x))
    (ok : Cover src rows W L R S) (size : ∀ i, ∀ x ∈ rows i, (S i x).card ≤ b) :
    ∃ out, (∀ i, (out i).Sublist (rows i)) ∧
      mass rows ≤ 3^b * (16 * mass out) ∧ Active src out W L R S := by
  obtain ⟨f,mid,sub,large,matchAll⟩ := choose_tints rows ss S
    (fun i x k => tint (block src W i x) (2^k.val)) size
  obtain ⟨out,part,second,back⟩ := reserve_both (fun i => (sub i).nodup (ss i))
    (fun i x => (L i x).val) (fun i x => (R i x).val)
    (fun i x h => fit i x ((sub i).subset h))
  have incl i := (part i).trans (sub i)
  exact ⟨out,incl,large.trans (Nat.mul_le_mul_left _ second),
    fun i x h => fit i x ((incl i).subset h),back,ok.restrict ss incl,
    f,fun i x h => matchAll i x ((part i).subset h)⟩

def factor (b r : ℕ) := 8*(r*3^b*16)^2

theorem flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (sub : ∀ i, (rows i).Sublist (src i)) (share : M ≤ r*mass rows)
    (fit : ∀ i, ∀ x ∈ rows i, Fits src (M/p) i x (L i x) (R i x))
    (ok : Cover src rows (M/p) L R S) (size : ∀ i, ∀ x ∈ rows i, (S i x).card ≤ b) :
    Flat n p 6 M (factor b r) := by
  obtain ⟨out,part,low,act⟩ := Shore.select (fun i => (sub i).nodup (ss i)) fit ok size
  have incl i := (part i).trans (sub i)
  have base : Support src out 6 := by
    refine ⟨fun i _ _ h => listBefore_of_sublist (ss i) (incl i) h,?_,free⟩
    intro i j x y ne a c d e
    exact one ne ((incl i).subset a) ((incl j).subset c) ((incl i).subset d) ((incl j).subset e)
  apply LastArc.trim ss hp long cap (fun i => (out i).toFinset)
    (fun i _ m => List.mem_toFinset.mpr ((incl i).subset (List.mem_toFinset.mp m)))
    _ (act.legal ss base incl one)
  simp only [List.toFinset_card_of_nodup ((incl _).nodup (ss _)),mul_assoc]
  exact share.trans (Nat.mul_le_mul_left _ low)

end OnlineReachabilityPreservers.Shore
