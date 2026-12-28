import RelaySafety
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}


theorem prep_fixed (hn : 2 ≤ n) (limit : WireLimit n c bits q)
    (P : Neighbors n) (A : State n) (a : Shift (addresses₁ n) q) (σ H : Nat) :
    Fixed (preparation P A a bits σ H) (prepare σ H) :=
  fun u v => (preparation_ok hn limit P A a σ H u v).1

theorem delay_safe {L : Nat} {u v : Shift (addresses₁ n) (delaySize σ L)}
    (hn : 2 ≤ n) (limit : WireLimit n c bits (delaySize σ L))
    (hp : P x=P' x) (ha : A x=A' x) (h : net x=net' x) (hf : FitsPorts net (P x) x)
    (hw : privateWord u x=privateWord v x) (k : Nat) :
    Safe (P x) x (delayed P A net bits σ L k u) (delayed P' A' net' bits σ L k v)
      (PortExecution.delayed P A net bits σ L (3*k) u (zeroDelay σ L) x =
      PortExecution.delayed P' A' net' bits σ L (3*k) v (zeroDelay σ L) x) := by
  let B := 2*L
  let H := stored L B
  have first := prepare_safe limit hp ha hw σ H
  have bound : width L B ≤ H := by unfold H stored; omega
  have second := first.next (prep_fixed hn limit P A u σ H) (prep_fixed hn limit P' A' v σ H)
    (fun z => single_safe limit hn h hf z.1 (z.2 _ bound (zeroDelay σ L))
        σ L B (L+B) (3*k) (L+B+delaySize σ L))
  exact second.weaken (fun z => vote₁ h hf z.1.1 ha z.2 bits σ L)

theorem serial_safe (hn : 2 ≤ n) (limit : WireLimit n c bits 1)
    (hp : P x=P' x) (ha : A x=A' x) (h : net x=net' x) (hf : FitsPorts net (P x) x)
    (σ T : Nat) :
    Safe (P x) x (serial P A net bits σ T) (serial P' A' net' bits σ T)
      (PortExecution.serial P A net bits σ T x = PortExecution.serial P' A' net' bits σ T x) := by
  let B := 4*T
  let H := stored T B
  let Y := stored H B
  let a := plain (addresses₁ n)
  let u := fun _ : Fin n => a
  let v := fun _ : Fin n => plain (addresses₂ n)
  let cap := capacity₁ σ H B
  let cap' := capacity₂ σ T B
  let R := PortMarks.base P A a bits σ Y
  let R' := PortMarks.base P' A' a bits σ Y
  let J := readSingles net bits σ H B R
  let J' := readSingles net' bits σ H B R'
  let U := RawQueue.run J (H+B) cap u (H+B+1)
  let U' := RawQueue.run J' (H+B) cap u (H+B+1)
  have first := prepare_safe limit hp ha (a:=a) (a':=a) rfl σ Y
  have f := prep_fixed hn limit P A a σ Y
  have f' := prep_fixed hn limit P' A' a σ Y
  have second := first.next f f' (fun z =>
    single_safe (u:=u) (v:=u) limit hn h hf z.1 rfl σ H B (H+B) cap (H+B+1))
  have g := f.cat (B:=fun y _ => DeliveryBudget.search J (H+B) cap u (H+B+1) y)
    (fun y _ => (search_ok limit (ids₁_bound hn) J (H+B) cap u (H+B+1) y).1)
  have g' := f'.cat (B:=fun y _ => DeliveryBudget.search J' (H+B) cap u (H+B+1) y)
    (fun y _ => (search_ok limit (ids₁_bound hn) J' (H+B) cap u (H+B+1) y).1)
  have third := second.next g g' (fun z =>
    exchanges_safe hn limit hp ha z.2 z.1.1 σ H B)
  have w := g.cat (B:=fun y _ => exchanges P R A U bits σ H B y)
    (fun y _ => (relay_ok hn limit P R A U σ H B y).1)
  have w' := g'.cat (B:=fun y _ => exchanges P' R' A' U' bits σ H B y)
    (fun y _ => (relay_ok hn limit P' R' A' U' σ H B y).1)
  have fourth := third.next w w' (fun z =>
    double_safe (u:=v) (v:=v) limit h hf z.1.1.1 z.2 rfl σ T B (T+B) cap' (T+B+1))
  exact fourth.weaken (fun z => vote₂ h hf z.1.1.1.1 z.1.2 ha z.2 bits σ T)
#print axioms delay_safe
#print axioms serial_safe
end CheckTemporal
