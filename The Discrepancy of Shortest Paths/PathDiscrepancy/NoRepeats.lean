import PathDiscrepancy.IntervalGap
import PathDiscrepancy.RunCover

/-! Proposition 5.7, No Repeats. The two blocks are distinct. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

theorem Extraction.no_repeats (hc : Undirected P) (pos : 0 < k) (run : Extraction P k Y C)
    {q A B : List V} (hq : q ∈ P) (u : A ∈ C) (v : B ∈ C) (ne : A ≠ B)
    {a b c d : V} (ha : a ∈ A) (hb : b ∈ B) (hz : c ∈ A) (hd : d ∈ B)
    (sub : [a,b,c,d].Sublist q) : False := by
  induction run with
  | stop => simp at u
  | @step Y C p hp sz rest ih =>
    have later := (rest.valid hc pos).1.inside
    rcases mem_insert.mp u with rfl|u <;> rcases mem_insert.mp v with rfl|v
    · exact ne rfl
    · have mid := later (mem_biUnion.mpr ⟨B,v,List.mem_toFinset.mpr hb⟩)
      exact block_gap hc hp hq ha hz mid
        ((show [a,b,c].Sublist [a,b,c,d] from List.sublist_append_left [a,b,c] [d]).trans sub)
    · have mid := later (mem_biUnion.mpr ⟨A,u,List.mem_toFinset.mpr hz⟩)
      exact block_gap hc hp hq hb hd mid ((List.sublist_cons_self a [b,c,d]).trans sub)
    exact ih u v

end PathDiscrepancy
