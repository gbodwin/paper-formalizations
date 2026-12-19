import OnlineReachabilityPreservers.ShoreClasses
import OnlineReachabilityPreservers.ShoreDirected
import OnlineReachabilityPreservers.CrestFlat

/-! A color for each diagonal suffices. The order of operations matters:
first freeze the source grid and the marked sublists, then take a color
class, then reserve the two external routes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W q M r : ℕ} {src rows : Family n p} {f : Score n p}

/-- Different paths can use unrelated colorings. -/
def Paint (src rows : Family n p) (W q : ℕ) (f : Score n p) :=
  ∃ c : Fin p → Fin n → Fin q,
    ∀ i, ∀ x ∈ rows i, ∀ y ∈ rows i, Diagonal src rows W f i x y → c i x ≠ c i y

theorem painted_split (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (part : ∀ i, (rows i).Sublist (src i))
    (go : ∀ i, ∀ x ∈ rows i, Moves src W i x)
    (score : Between src W f) (hq : 0 < q) (paint : Paint src rows W q f) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧
      mass rows ≤ 96*q*mass out ∧
      HalfBridgeFree (Before (marked src W (fun i => (out i).toFinset))) 6 := by
  obtain ⟨c,proper⟩ := paint
  let : NeZero q := ⟨hq.ne'⟩
  let color (i x) := (shade src W f i x,c i x)
  have nd i := (part i).nodup (ss i)
  obtain ⟨mid,sub,low,matchAll⟩ := largest_class rows nd color
  obtain ⟨out,cut,keep,back⟩ := reserve_both (src:=src) (W:=W)
    (fun i => (sub i).nodup (nd i))
    (fun i x => (left src W i x).val) (fun i x => (right src W i x).val)
    (fun i x h => fits ss (go i x ((sub i).subset h)))
  have incl i := (cut i).trans (sub i)
  have full i := (incl i).trans (part i)
  have base : Support src out 6 := by
    refine ⟨fun i _ _ h => listBefore_of_sublist (ss i) (full i) h,?_,free⟩
    intro i j x y ne a b d e
    exact one ne ((full i).subset a) ((full j).subset b) ((full i).subset d) ((full j).subset e)
  have eq (i) (x) (a : x ∈ out i) (y) (b : y ∈ out i) : color i x = color i y :=
    matchAll i x ((cut i).subset a) y ((cut i).subset b)
  have safe := barrier_of_independent ss base one part incl score
    (fun i x h => go i x ((incl i).subset h)) back
    (fun i x a y b => congrArg Prod.fst (eq i x a y b))
    (fun i x a y b e => proper i x ((incl i).subset a) y ((incl i).subset b) e
      (congrArg Prod.snd (eq i x a y b)))
  refine ⟨out,incl,?_,safe.legal ss base full⟩
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at low
  exact (low.trans (Nat.mul_le_mul_left _ keep)).trans_eq (by ring)

def cost (q r : ℕ) := r*(96*q)

theorem painted_flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (share : M ≤ r*mass rows)
    (go : ∀ i, ∀ x ∈ rows i, Moves src (M/p) i x)
    (score : Between src (M/p) f) (hq : 0 < q) (paint : Paint src rows (M/p) q f) :
    Flat n p 6 M (Crest.fee (cost q r)) := by
  obtain ⟨out,sub,low,legal⟩ := painted_split ss free one part go score hq paint
  have incl i := (sub i).trans (part i)
  apply Crest.trim ss hp long cap (fun i => (out i).toFinset)
    (fun i _ m => List.mem_toFinset.mpr ((incl i).subset (List.mem_toFinset.mp m))) _ legal
  simp only [List.toFinset_card_of_nodup ((incl _).nodup (ss _)),cost,mul_assoc]
  rw [← mul_assoc 96]
  exact share.trans (Nat.mul_le_mul_left _ low)

end OnlineReachabilityPreservers.Shore
