import TreeInput
namespace GraphRegularity.Gate.Balanced.Buffer
open Machine Addr Cost
variable {n b D : ℕ} {w : DistQ n}
def code := blank ⋉ lane 0 ⋉ lane 0 ⋉ lane 2 ⋉ lane 2 ⋉ amounts ⋉ unit 1 ⋉ unit 0
def time (n W : ℕ) :=
  let a := laneTime n W 0
  let c := laneTime n W 2
  blankTime n W+(a+(a+(c+(c+(amountsTime n W+(ticks n W 1+ticks n W 0+1)+1)+1)+1)+1)+1)+1
def beginWith (n : ℕ) (m : Store) := S.go [code] (fresh n) ⟨m,[],[]⟩ []
theorem write (h : Key.Input b D w) :
    let W := Key.width n b
    let m := buf W D w
    Within Addr.step (time n W) (beginWith n m) (.go [] (fresh n) ⟨m,[],Key.mem b w D⟩ []) := by
  intro W m
  let r := (loopReady n).toReady
  have a := zeros (e:=⟨m,[],[]⟩) (b:=b) (D:=D) (w:=w) rfl
  have z : Bits b ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
  have blankRow (t : Store) := laneT r rfl (e:=⟨m,[],t⟩) (D:=D) (w:=w) (i:=0) rfl rfl z
  have gridRow (t : Store) := laneT r rfl (e:=⟨m,[],t⟩) (D:=D) (w:=w) (i:=2) rfl rfl (WL.natBit h.hd)
  have weightsRow (t : Store) := weights (e:=⟨m,[],t⟩) (D:=D) rfl h.hw
  have u (t : Store) := unitT r (e:=⟨m,[],t⟩) (b:=b) (D:=D) (w:=w) (i:=1)
    (x:=1) rfl rfl WL.oneBit
  have v (t : Store) := unitT r (e:=⟨m,[],t⟩) (D:=D) (w:=w) (i:=0) rfl rfl z
  have f := a.seq ((blankRow _).seq ((blankRow _).seq ((gridRow _).seq ((gridRow _).seq
    ((weightsRow _).seq ((u _).seq (v _)))))))
  rw [Key.mem,formatU]
  simpa only [store,List.append_nil,rest,vector,Key.data,table_cons,show table W []=[] from rfl,
    List.append_assoc,List.nil_append] using! f []
end GraphRegularity.Gate.Balanced.Buffer
