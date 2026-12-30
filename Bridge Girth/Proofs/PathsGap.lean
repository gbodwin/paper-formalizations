import SimplePaths
set_option autoImplicit false
namespace Bridge.Clean.Paths
open Offline Flow
open scoped Classical
variable {V : Type} {G Y : V → V → Prop} {x y z : V}
    {d : V × V} {b n p k N T K : Nat} {l : List (V × V)}

def ExactGap (n p T K : Nat) :=
  ∃ (V : Type) (G : Net V) (D pay : List (V × V)) (cap : V → V → Nat) (b : Nat),
    LP.Exact G (fun x => ∃ d∈D, x=d.1 ∨ x=d.2) n ∧
    D.Nodup ∧ D.length=p ∧ (∀ d∈D, d.1≠d.2) ∧ 0<b ∧ 0<price pay cap ∧
    (∀ d∈D, PathLP G cap b d) ∧
    (∀ Y, Buys G Y D → (T*price pay cap)^2 ≤ n^3*(K*(cost pay Y*b))^2)

theorem exactGap (a : Flow.Gap n p T K) : ExactGap n p T K := by
  obtain ⟨V,G,nodes,D,pay,cap,b,h⟩ := a
  refine ⟨V,G,D,pay,cap,b,LP.isolates h.size h.ends ?_,h.pairs,h.number,
    fun d i => (h.covered d i).2.2,h.denom,h.positive,fun d i => fromSupport (h.fractional d i),
    h.integral⟩
  rintro _ ⟨d,i,rfl|rfl⟩
  · exact (h.covered _ i).1
  exact (h.covered _ i).2.1

open Matching
theorem theorem6 (K : Nat) (pk : 1≤K)
    (external : Eventually (fun n => 1024000*(n/20)≤M n ∧ K*M n≤(n/4)^2)) :
    Eventually (fun n => ExactGap n (M n) (M n) (4096000*27) ∧
      ∀ p T, 0<p → p≤K*M n → Offline.Opt n p T → ExactGap n p T (4096000*(27+2*K))) := by
  obtain ⟨l,t⟩ := Flow.theorem6 K pk external
  exact ⟨l,fun n h => ⟨exactGap (t n h).1,fun p T a b e => exactGap ((t n h).2 p T a b e)⟩⟩
end Bridge.Clean.Paths
