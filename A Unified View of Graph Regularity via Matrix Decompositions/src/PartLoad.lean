import PartWidths
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
open Handoff
abbrev Source := ℕ × ℕ × Store × Store × Store × Store
abbrev Loaded := ℕ × ℕ × Store × Store × Store
def source (b : ℕ) (A : MatrixQ n) (C ε : ℚ) : Source :=
  (n,b,Compact.pack [0,1,C],Compact.encode ε,Compact.pack [4,2,n],Compact.pack (Compact.matrix A))
def loaded (b : ℕ) (A : MatrixQ n) (C ε : ℚ) : Loaded :=
  (n,b,Compact.pack (Launch.fields n C ε),Compact.pack (Compact.matrix A),Compact.pack [1,ε])
def load : Box Source Loaded :=
  (copy Symbol).route (fun (n,b,h,e,t,m) => ((e,t),(n,b,h,m))) (fun (e,v) (n,b,h,m) => ((h,v),n,b,m,e)) ▷▷
  (move Symbol).route id (fun h (n,b,m,e) => (n,b,h,m,Compact.encode 1 ++ e))
def loadCost (n b : ℕ) :=
  let w := Calib.width n b
  Box.join (Copy.time (w+1)) (Copy.time (3*(w+1)))
theorem small {x : ℚ} {w : ℕ} (h : Fits w (rep x)) : (Compact.encode x).length ≤ w+1 := by
  simpa [Compact.encode,record] using Compact.minimal h
theorem loadT (A : MatrixQ n) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    load.Runs (loadCost n b) (source b A C ε) (loaded b A C ε) := by
  let w := Calib.width n b
  let h := Compact.pack [0,1,C]
  let t := Compact.pack [4,2,n]
  let m := Compact.pack (Compact.matrix A)
  let e := Compact.encode ε
  have z := Compact.Graph.header n hc he
  have sz (x : ℚ) (hx : x ∈ Launch.fields n C ε) := small (z x hx)
  have le : e.length ≤ w+1 := sz ε (by simp [Launch.fields])
  have lh : h.length ≤ 3*(w+1) := by
    have x := sz 0 (by simp [Launch.fields])
    have y := sz 1 (by simp [Launch.fields])
    have r := sz C (by simp [Launch.fields])
    simp only [h,Compact.pack,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,w]
    omega
  unfold load
  refine Box.Runs.seqT (y:=((h,e++t),n,b,m,e)) ?_ ?_
  · apply Box.wiring _ _ _ (n,b,h,m) ((copyT e t).mono (show Copy.time e.length ≤ Copy.time (w+1) by
      unfold Copy.time;gcongr)) <;> rfl
  · apply Box.wiring _ _ _ (n,b,m,e) ((moveT h (e++t)).mono (show Copy.time h.length ≤ Copy.time (3*(w+1)) by
      unfold Copy.time;gcongr))
    · rfl
    · simp [loaded,Launch.fields,h,m,e,t,Compact.pack,List.append_assoc]
end GraphRegularity.Gate.Trial.Partition
