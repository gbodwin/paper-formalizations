import OnlineReachabilityPreservers.BayReturn

/-! A short row only contributes a piece at slot zero. On every used
piece the old slot survives the change in the dependent index type. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem slot_ext {i j : ListBlockIndex rows W} (par : i.fst = j.fst)
    (slot : i.snd.val = j.snd.val) : i = j := by
  rcases i with ⟨a,u⟩
  rcases j with ⟨b,v⟩
  change a = b at par
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext slot)

theorem slot_zero {i : ListBlockIndex rows W} {x} (hx : x ∈ marked rows W T i)
    (short : (rows i.fst).length ≤ W) : i.snd.val = 0 := by
  obtain ⟨m,e,_⟩ := mem_marked.mp hx
  exact e.symm.trans (Nat.div_eq_of_lt ((List.idxOf_lt_length_iff.mpr m).trans_le short))

theorem project (ss : ∀ i, (rows i).Nodup) {i x y}
    (step : Before (marked rows W T) i x y) : Before rows i.fst x y := by
  have a := splitListPaths_disjointContiguousPieces rows W
  exact a.project ss (listBefore_of_sublist (a.simple_of_simple_source ss i)
    List.filter_sublist step)

def slot (cut : Fin p → List (Fin n)) (i : ListBlockIndex rows W) : ListBlockIndex cut W :=
  ⟨i.fst,⟨min i.snd.val ((cut i.fst).toFinset.card/W),Nat.lt_succ_of_le (min_le_right ..)⟩⟩

theorem Trace.slot_val (h : Trace rows cut W)
    {i : ListBlockIndex rows W} {x} (hx : x ∈ marked rows W T i) :
    (slot cut i).snd.val = i.snd.val := by
  apply Nat.min_eq_left
  by_cases long : W < (rows i.fst).length
  · rw [h.keep _ long]
    exact Nat.le_of_lt_succ i.snd.isLt
  rw [slot_zero hx (not_lt.mp long)]
  exact Nat.zero_le _

theorem Trace.slot_inj (h : Trace rows cut W)
    {i j : ListBlockIndex rows W} {x y} (hx : x ∈ marked rows W T i)
    (hy : y ∈ marked rows W T j) (e : slot cut i = slot cut j) : i = j :=
  slot_ext (show (slot cut i).fst = (slot cut j).fst from congrArg Sigma.fst e)
    ((h.slot_val hx).symm.trans ((congrArg (fun z => z.snd.val) e).trans (h.slot_val hy)))

theorem Trace.preserve (h : Trace rows cut W) (ss : ∀ i, (rows i).Nodup)
    {i : ListBlockIndex rows W} {x y} (step : Before (marked rows W T) i x y)
    (kept : Before cut i.fst x y) : Before (marked cut W T) (slot cut i) x y := by
  have mem {z} (m : z ∈ marked rows W T i) (a : z ∈ cut i.fst) :
      z ∈ marked cut W T (slot cut i) := by
    obtain ⟨_,e,t⟩ := mem_marked.mp m
    refine mem_marked.mpr ⟨a,?_,t⟩
    rw [h.slot_val m]
    change (cut i.fst).idxOf z / W = _
    by_cases long : W < (rows i.fst).length
    · rwa [h.keep _ long]
    rw [slot_zero m (not_lt.mp long)]
    exact Nat.div_eq_of_lt ((List.idxOf_lt_length_iff.mpr a).trans_le
      ((h.sub i.fst).length_le.trans (not_lt.mp long)))
  rcases listBefore_total (mem step.1 kept.1) (mem step.2.1 kept.2.1) (listBefore_ne kept) with e|e
  · exact e
  exact (kept.2.2.not_ge (project (fun i => (h.sub i).nodup (ss i)) e).2.2.le).elim

end OnlineReachabilityPreservers.Bay
