import LinkWiden
import LinkBinary
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Pad
open Compact
variable {D W : ℕ} {v : DistQ n}
def unitPair := record 1 0 ++ record 1 1
def send : Box (ℕ × Store) (ℕ × Store) where
  S := Compact.State
  start x := .next x.1 (unitPair++x.2) []
  step := Compact.step
  out
    | .done W m => some (W,m)
    | _ => none
def gridCode (d : ℕ) := record (d+1) d
def padTime (n W : ℕ) :=
  let t := Compact.per W
  t+(t+(t+n*t))+((n+3)*(W+1)+1+1)
theorem prepare (l : w ≤ W) (h : D+1 ≤ W) (hv : ∀ i, Fits w (rep (v i))) :
    send.Runs (padTime n W) (W,gridCode D++vcode w v) (W,Balanced.Buffer.buf W D v) := by
  let y := vcode w v
  let c := gridCode D
  let a := (record W 0).reverse
  let b := (record W 1).reverse++a
  let z := (record W D).reverse++b
  have e : 1 ≤ W := by omega
  have g : Fits (D+1) (rep ↑D) := fits_bits (WL.natBit le_rfl)
  have i := fixed 0 (by unfold Fits rep; decide) e (record 1 1++(c++y)) []
  have j := fixed 1 (by unfold Fits rep; decide) e (c++y) a
  have k := field h g y b
  have t := fields l (Addr.row v) (by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact hv p) z
  rw [List.append_nil] at i
  rw [show (Addr.row v).length=n by simp [Addr.row]] at t
  have u := i.trans (j.trans (k.trans t))
  let m := Balanced.Buffer.buf W D v
  have eq : (table W (Addr.row v)).reverse++z = m.reverse := by
    simp [m,Balanced.Buffer.buf,Balanced.Buffer.data,table_cons,z,b,a,List.append_assoc]
  rw [eq,←List.append_assoc] at u
  have f := Compact.flipT W m.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,show m.length=(n+3)*(W+1) by
    simp [m,Balanced.Buffer.buf,Balanced.Buffer.data,table_length,Addr.row];ring] at f
  exact ⟨_,u.trans (.cons rfl f),rfl,rfl⟩
end Pad
end GraphRegularity.Gate.Trial.Handoff
