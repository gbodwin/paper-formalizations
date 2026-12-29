import LaunchRead
namespace GraphRegularity.Gate.Launch
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {A : MatrixQ n} {C ε : ℚ}
def code := rowCode 6 ⋉ rowCode 5 ⋉ rowCode 4 ⋉ rowCode 3 ⋉ rowCode 2 ⋉ write 1 ⋉ write 0
def price (n w : ℕ) :=
  let R := rowTime n w
  R 6+(R 5+(R 4+(R 3+(R 2+(ticks n w 1+ticks n w 0+1)+1)+1)+1)+1)+1
def start (n : ℕ) (m t : Store) := S.go [code] (fresh n) ⟨m,[],t⟩ []
theorem assemble (A : MatrixQ n) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let m := header w n C ε
    Within Addr.step (price n w) (start n m (mcode w A))
      (.go [] (fresh n) ⟨m,[],memory w (Calib.input A C ε)⟩ []) := by
  intro w m
  have h : b+4 ≤ B n b := (Calib.large n b).trans (Weak.roomInput _ _)
  have j : n ≤ B n b := (Nat.le_add_left _ _).trans (Weak.roomInput n (Calib.bits n b))
  have hn := WL.natBit j
  have a := hc.mono (show b ≤ B n b by omega)
  have e := he.mono (show b ≤ B n b by omega)
  have u : Bits (B n b) ((2:ℚ):ℝ) := by simpa using WL.natBit (show 2 ≤ B n b by omega)
  have v : Bits (B n b) ((4:ℚ):ℝ) := by simpa using WL.natBit (show 4 ≤ B n b by omega)
  have z : Bits (B n b) ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
  have t := (loopReady n).toReady
  have p := (laneT (C:=C) (ε:=ε) (i:=6) rfl hn (mcode w A)).seq
    ((laneT (C:=C) (ε:=ε) (i:=5) rfl u _).seq
    ((laneT (C:=C) (ε:=ε) (i:=4) rfl v _).seq
    ((laneT (C:=C) (ε:=ε) (i:=3) rfl e _).seq
    ((laneT (C:=C) (ε:=ε) (i:=2) rfl a _).seq
    ((readT t (C:=C) (ε:=ε) (i:=1) (b:=b) (x:=1) rfl WL.oneBit _).seq
    (readT t (C:=C) (ε:=ε) (i:=0) rfl z _))))))
  rw [formatU]
  simp only [rest,vector,List.append_assoc,table_cons,show table w [] = [] from rfl,List.nil_append]
  exact p []
end GraphRegularity.Gate.Launch
