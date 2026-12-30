import LPClear
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}

open Dye
def amount (u : Env X R) : List X → R
  | [] => 0
  | i::l => u i + amount u l

theorem sums {l : List X} (h : l ⊆ xs) : Linear xs (fun u : Env X R => amount u l) := by
  induction l with
  | nil => exact .fixed Q.zero
  | cons i l ih =>
    exact .add (.var (h (.head _))) (ih (fun _ m => h (.tail _ m)))

theorem nat {i : Nat} : Q (i:R) := by
  simpa only [Ring.intCast_natCast] using Q.ofInt (R:=R) (i:Int)

theorem clearSum {w : X → Nat} {d : Nat} {l : List X}
    (h : ∀ i∈l, u i * (d:R)=(w i:R)) : amount u l * (d:R)=(total l w:R) := by
  induction l with
  | nil => simp only [amount,total,List.map_nil,List.sum_nil];grind
  | cons i l ih =>
    have a := ih (fun _ m => h _ (.tail _ m))
    have b := h _ (.head _)
    change (u i+amount u l)*(d:R)=((w i+total l w:Nat):R)
    grind

theorem natural {a b : Nat} (h : (a:R)≤(b:R)) : a≤b := by
  apply Classical.byContradiction
  intro n
  have := natCast_lt_natCast_of_lt (R:=R) b a (by omega)
  grind

theorem maximum (nd : xs.Nodup) (q : Q B) (lin : ∀ i∈fs, Linear xs i)
    (obj : Linear xs f) (h : Valid xs B fs u) :
    ∃ v, Valid xs B fs v ∧ (∀ z, Valid xs B fs z → f z≤f v) ∧
      ∃ (d : Nat) (w : X → Nat), 0<d ∧ ∀ i∈xs, v i*(d:R)=(w i:R) := by
  obtain ⟨v,a,z,t⟩ := optimum nd q lin obj ⟨u,h⟩
  exact ⟨v,a,t,clearAll z (fun i m => (a.1 i m).1)⟩
end Bridge.Clean.LP
