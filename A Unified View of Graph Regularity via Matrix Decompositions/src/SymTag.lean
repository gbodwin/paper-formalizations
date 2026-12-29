import SymFlag
import SymCalibrate
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
theorem retag {n b j : ℕ} (hn : n ≤ b) (hj : j ≤ b) (a C ε P : ℚ) :
    let w := precision n b
    let h := table w (spec n j a C ε)
    (exec rebuild).Runs (rebuildTime n w) (n,h,[],record w P) (n,h,[],header w n j P) := by
  intro w h
  let e : Env := ⟨h,[],record w P⟩
  let zc := store e (record w j)
  let c := store zc (record w n)
  let d := store c (record w 1)
  have z : Bits b ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
  have u := Orbit.constant (n:=n) (e:=e) (xs:=spec n j a C ε) (i:=3) (b:=b) rfl rfl (WL.natBit hj)
  have v := Orbit.constant (n:=n) (e:=zc) (xs:=spec n j a C ε) (i:=2) (b:=b) rfl rfl (WL.natBit hn)
  have p := Orbit.constant (n:=n) (e:=c) (xs:=spec n j a C ε) (i:=1) (b:=b) rfl rfl WL.oneBit
  have q := Orbit.constant (n:=n) (e:=d) (xs:=spec n j a C ε) (i:=0) (b:=b) rfl rfl z
  apply execT
  simpa only [e,zc,c,d,h,store,header,Orbit.fields,table_cons,show table w []=[] from rfl,
    List.append_nil] using! u.seq (v.seq (p.seq q))


theorem unitTest (he : Bits b (ε:ℝ)) (n j : ℕ) (a C : ℚ) :
    let w := precision n b
    let h := table w (spec n j a C ε)
    (flag 4 1).Runs (elapsed w 4 1) h (h,decide (ε ≤ 1)) :=
  flagT (xs:=spec n j a C ε) (i:=4) (l:=1) (x:=ε) (y:=1) rfl rfl he WL.oneBit n
end GraphRegularity.Gate.Trial.Symmetric
