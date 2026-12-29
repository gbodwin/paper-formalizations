import PartSkip
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
open Handoff.Exhaust
theorem blockT (l : List V) (h : l.Nodup) :
    Exhaust.block l.length=Pool.input l (TableRun.allSides l) := by
  simp only [Exhaust.block,←words l h,Exhaust.emit,Pool.input,TableRun.allSides,←List.map_reverse,List.flatMap_map,Exhaust.word]
def tiles : Box (ℕ × Tape × Rows) (ℕ × Tape × Rows) where
  S := State
  start x := .flip x.1 x.2.1 x.2.2 []
  step := step
  out
    | .done n f y => some (n,f,y)
    | _ => none
def wall (n a : ℕ) := Exhaust.span a+1+(2^a*stride n+1)
def sets (f : V → Bool) (l : List V) := expand f l (TableRun.allSides (l.filter f))
theorem tilesT (f : V → Bool) (l : List V) (hl : l.Nodup) :
    let n := l.length
    let a := (l.filter f).length
    let t := tags f l
    tiles.Runs (wall n a) (n,t,Exhaust.block a) (n,t,Pool.input l (sets f l)) := by
  intro n a t
  have h : ∀ S ∈ TableRun.allSides (l.filter f), ∀ i ∈ S, f i = true := by
    intro S hs i hi
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp hs
    exact (List.mem_filter.mp ((List.mem_sublists.mp u).subset (List.mem_toFinset.mp hi))).2
  have v := traverse f l hl _ h []
  rw [TableRun.all_length,List.append_nil,←blockT _ (hl.filter f)] at v
  have j := flip n t (Exhaust.block a) []
  rw [blockLen,List.append_nil] at j
  exact ⟨_,j.trans v,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Partition.Looped
