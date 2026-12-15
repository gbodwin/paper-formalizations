import OnlineReachabilityPreservers.ZoneCitrineCount
import OnlineReachabilityPreservers.ZoneCitrineReserve

/-! Two successive reserves provide exits with distinct continuation rows and terminal rows outside the return. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Ledger
variable {C B : Finset (Fin p)} {mid : Fin p → List (Fin n)}

def initial (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) :=
  (rows i).take ((rows i).length - L)

theorem initial_sub (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) :
    (initial rows L i).Sublist (rows i) := List.take_sublist ..

theorem exits (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (one : Rich rows mid C (D+3)) (two : Rich (initial mid L) core B (D+3)) :
    Exits rows core D L := by
  have lift (j) := (initial_sub mid L j).trans (one.sub j)
  intro i y on
  have hit := (two.sub i).subset on
  obtain ⟨f,good⟩ := choose_rows (D := D) (h := 0) free ((lift i).subset hit)
    (near (initial mid L) B y) (two.many i y on)
    (fun j m => (lift j).subset (mem_filter.mp m).2) ∅ (by simp)
  refine ⟨f,fun d => ?_⟩
  obtain ⟨m,_,joint⟩ := good d
  obtain ⟨reserved,hy⟩ := mem_filter.mp m
  let j := f d
  have present : y ∈ mid j := (initial_sub mid L j).subset hy
  have lt := (List.mem_take_iff_idxOf_lt present).mp hy
  obtain ⟨g,hg⟩ := interval_embedding (S := L) (mid j) ((one.sub j).nodup (ss _))
    (a := (mid j).idxOf y+1) (by change (mid j).idxOf y < (mid j).length - L at lt;omega)
  refine ⟨two.idle reserved,joint,g,fun t => ?_⟩
  have land := (hg t).1
  have step : Before mid j y (g t) := ⟨present,land,by rw [(hg t).2];omega⟩
  obtain ⟨c,hc⟩ := choose_rows (D := D) (h := 0) free ((one.sub j).subset land)
    (near rows C (g t)) (one.many j _ land) (fun _ m => (mem_filter.mp m).2) ∅ (by simp)
  refine ⟨listBefore_of_sublist (ss j) (one.sub j) step,c,fun r => ?_⟩
  obtain ⟨mc,mz⟩ := mem_filter.mp (hc r).1
  refine ⟨mz,?_,(hc r).2.2⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  have tail := (initial_sub mid L _).subset ((two.sub _).subset hu)
  rw [one.idle mc] at tail
  exact List.not_mem_nil tail

end OnlineReachabilityPreservers.Detour.Citrine
