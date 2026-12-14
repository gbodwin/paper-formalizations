import OnlineReachabilityPreservers.CragWitness

/-! An arbitrary independent restriction can be split after a fresh
selection. The competing peaks need never survive that selection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crag
open Finset Detour LastArc HalfCrossing NarrowBudget AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a b c d e : Fin p} {x y z t v m : Fin n}
open Comparison RowBand IncidenceSample
variable {original mid : Family n p} {r h g : ℕ}

theorem contained (sub : ∀ i, (mid i).Sublist (original i))
    (s : Rising mid i j a x y z) (R : Back mid x z a j v m d e) :
    footprint i j a d e x y z v m ⊆ Buttress.cells original := by
  have on {k u} (hit : u ∈ mid k) : (k,u) ∈ Buttress.cells original :=
    mem_pieceIncidences.mpr ⟨mem_univ _,(sub k).subset hit⟩
  simp only [footprint,insert_subset_iff,singleton_subset_iff]
  exact ⟨on s.1.first.1,on s.1.first.2.1,on s.1.last.1,on s.1.last.2.1,
    on s.1.direct.1,on s.1.direct.2.1,on R.first.1,on R.first.2.1,on R.next.1,
    on R.next.2.1,on R.land.1⟩

def Independent (src original : Family n p) :=
  ∀ F ∈ edges src, ¬ F ⊆ Buttress.cells original

theorem detect (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (sub : ∀ i, (original i).Sublist (src i))
    (stage : Stage original mid rows) (ind : Independent src original)
    (s : Exposed mid rows (mass original/p) i j a x y z) : False := by
  have incl i := (stage.source i).trans (sub i)
  have lift := LastArc.pull (fun i => (incl i).nodup (ss i)) stage.kept s.1
  obtain ⟨v,m,d,e,R⟩ := reversible stage.one stage.kept stage.ready s.1.1.last.2.1 s.2.2.2
  exact ind _ (certify one free (LastArc.pull ss incl lift) (R.lift ss incl))
    (contained stage.source lift R)

def budget := 8*512^2

theorem flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (sub : ∀ i, (original i).Sublist (src i))
    (ind : Independent src original) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass original) :
    Flat n p 6 (mass original) budget := by
  by_cases long : p ≤ mass original
  · have nd i := (sub i).nodup (ss i)
    have ok := localOrderAdmissible_of_sublist (half := true) ss sub free
    rcases prepare nd ok hp long with done|⟨mid,rows,stage⟩
    · exact done.weaken (by decide)
    obtain ⟨base,ready⟩ := stage.lower nd ok (out := rows) (fun _ => List.Sublist.refl _)
    exact LastArc.flat (fun i => (stage.source i).nodup (nd i)) base stage.kept ready hp long
      (sum_le_sum fun i _ => (stage.source i).length_le) stage.active
      (fun _ _ _ _ _ _ s => detect ss free one sub stage ind s)
  have few : mass original ≤ 1 * max n p := by omega
  exact (of_full (Cascade.linear hn hp pos (by decide : 0 < 1) few) pos).weaken (by decide)

theorem lift_mass (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (sub : ∀ i, (original i).Sublist (src i))
    (ind : Independent src original) (hn : 0 < n) (hp : 0 < p)
    (pos : 0 < mass src) (big : mass src ≤ r*mass original) :
    Flat n p 6 (mass src) (r*budget) := by
  obtain ⟨v,hv,q,hq,l,ps,pl,low,witness⟩ :=
    Crag.flat ss free one sub ind hn hp (Nat.pos_of_mul_pos_left (pos.trans_le big))
  refine ⟨v,hv,q,hq,l,ps,pl,?_,witness⟩
  rw [mul_assoc]
  exact big.trans (Nat.mul_le_mul_left _ low)

end OnlineReachabilityPreservers.Crag
