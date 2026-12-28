import ThreeSafety
import SpannerBudget
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}

open RestorableShortestPaths.Distributed.Sample RestorableShortestPaths.Distributed.Additive CheckSpannerBudget
variable {f : Nat} {C C' : Finset (Fin n)} {m' : Nat} {edge : Fin m → Arc (Fin n)}
    {edge' : Fin m' → Arc (Fin n)}

def announce (P : Neighbors n) (C : Finset (Fin n)) (f : Nat) : Lines n :=
  fun u _ => signals P C f u

theorem with_signals {F G : Lines n} {a b : Notices n} (hp : P x = P' x)
    (own : x ∈ C ↔ x ∈ C')
    (h : Safe (P x) x F G (acknowledge P a x = acknowledge P' b x)) (f : Nat) :
    Safe (P x) x (cat (announce P C f) F) (cat (announce P' C' f) G)
      (∀ y ∈ P x, Additive.keep P C f a x y = Additive.keep P' C' f b x y) := by
  have bitx : bit C x = bit C' x := by simp [bit,own]
  have first : Safe (P x) x (fun u _ => [some [bit C u]]) (fun u _ => [some [bit C' u]])
      (∀ y ∈ P x, bit C y = bit C' y) := by
    refine fixed_out (fun _ => by rw [bitx]) ?_
    intro e y hy
    simpa using e y hy
  have shortx (e : ∀ y ∈ P x, bit C y = bit C' y) :
      short (P x) (bit C) f = short (P' x) (bit C') f := by
    rw [←hp,(attach_local (P x) e).1]
  have pre : Safe (P x) x (announce P C f) (announce P' C' f)
      ((∀ y ∈ P x, bit C y = bit C' y) ∧
       ∀ y ∈ P x, short (P y) (bit C) f = short (P' y) (bit C') f) := by
    refine first.next (k:=1) (C:=fun u _ => [some [short (P u) (bit C) f]])
      (D:=fun u _ => [some [short (P' u) (bit C') f]])
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro e
    refine fixed_out (fun _ => by rw [shortx e]) ?_
    intro r y hy
    simpa using r y hy
  refine (pre.next (k:=2) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => h)).weaken ?_
  rintro ⟨⟨hb,hs⟩,ha⟩ y hy
  simp only [Additive.keep,ha,hb y hy,hs y hy,bitx,shortx hb]

theorem spanner₂_safe {z : Tape₂ n m c σ} {z' : Tape₂ n m' c σ}
    (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n) (D : Nat)
    (hp : P x=P' x) (ht : distribute (ordered edge) z.1 x=distribute (ordered edge') z'.1 x)
    (hsx : x ∈ C ↔ x ∈ C') (hr : x ∈ roots z.2.1 ↔ x ∈ roots z'.2.1)
    (hw : privateWord z.2.2 x = privateWord z'.2.2 x) :
    Safe (P x) x (cat (announce P C 2) (all₂ P edge D C z))
      (cat (announce P' C' 2) (all₂ P' edge' D C' z'))
      (∀ y ∈ P x, Additive.keep P C 2 (PortExecution.outputs₂ P edge c (pipeline n σ D 2) C z) x y =
       Additive.keep P' C' 2 (PortExecution.outputs₂ P' edge' c (pipeline n σ D 2) C' z') x y) :=
  with_signals hp hsx (all₂_safe hn hs hsn D hp ht hsx hr hw) 2
#print axioms spanner₂_safe

theorem spanner₃_safe {z : Tape₃ n m c σ} {z' : Tape₃ n m' c σ}
    (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n) (D : Nat)
    (hp : P x=P' x) (ht : distribute (ordered edge) z.1 x=distribute (ordered edge') z'.1 x)
    (hsx : x ∈ C ↔ x ∈ C') (hr : x ∈ roots z.2.1 ↔ x ∈ roots z'.2.1)
    (hq : x ∈ roots z.2.2.1 ↔ x ∈ roots z'.2.2.1)
    (hw : privateWord z.2.2.2 x = privateWord z'.2.2.2 x) :
    Safe (P x) x (cat (announce P C 3) (all₃ P edge D C z))
      (cat (announce P' C' 3) (all₃ P' edge' D C' z'))
      (∀ y ∈ P x, Additive.keep P C 3 (PortExecution.outputs₃ P edge c (pipeline n σ D 8) C z) x y =
       Additive.keep P' C' 3 (PortExecution.outputs₃ P' edge' c (pipeline n σ D 8) C' z') x y) :=
  with_signals hp hsx (all₃_safe hn hs hsn D hp ht hsx hr hq hw) 3
#print axioms spanner₃_safe
end CheckTemporal
