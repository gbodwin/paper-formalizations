import TokenProof.Flow
open Finset
open scoped Classical
namespace TokenProof
noncomputable section
variable {X U : Type} [Fintype X] {a h k : ℕ}
  {E : Fin k → Type} [∀ i, Fintype (E i)]

structure Trace (a h : ℕ) (init : X → U) (src dst : ∀ i, E i → U) where
  state : ℕ → X → U
  move : ∀ i, X → E i
  start : state 0 = init
  stock : ∀ n ≤ k, Stock a h (k-n) (k+n) (state n)
  before : ∀ i, src i ∘ move i = state i.val
  after : ∀ i, dst i ∘ move i = state (i.val+1)
  even : ∀ i, Split (src i) (move i)
  spread : ∀ i e, load h (k-i.val-1) ≤ (fib (move i) e).card ∧
    (fib (move i) e).card ≤ load h (k+i.val)

theorem run (hp : 0 < h) (ap : 0 < a) (init : X → U) (src dst : ∀ i, E i → U)
    (left : ∀ i, regular a h (src i)) (right : ∀ i, regular a h (dst i))
    (mass : ∀ u, (fib init u).card = load h k*a) :
    Nonempty (Trace a h init src dst) := by
  let S (n : ℕ) := {f : X → U // Stock a h (k-n) (k+n) f}
  let initial : S 0 := ⟨init,fun u => by simp [mass]⟩
  have step (i : Fin k) (f : S i.val) := one (l := k-i.val-1) (r := k+i.val) hp ap
    (left i) (right i) (f := f.val) (by rw [show k-i.val-1+1 = k-i.val by omega]; exact f.property)
  choose b hb using step
  let advance (i : Fin k) (f : S i.val) : S (i.val+1) :=
    ⟨dst i ∘ b i f,by rw [← Nat.sub_sub,← Nat.add_assoc]; exact (hb i f).2.2.2⟩
  let Z (n : ℕ) := n ≤ k → S n
  let t : ∀ n, Z n := Nat.rec (motive := Z) (fun _ => initial)
    (fun n prev hn => advance ⟨n,hn⟩ (prev (by omega)))
  let state (n : ℕ) : X → U := if hn : n ≤ k then (t n hn).val else init
  refine ⟨⟨state,fun i => b i (t i.val i.isLt.le),?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [state,dite_eq_left (Nat.zero_le k)]; rfl
  · intro n hn; rw [show state n = (t n hn).val by simp [state,hn]]
    exact (t n hn).property
  · intro i
    rw [show state i.val = (t i.val i.isLt.le).val by simp [state,i.isLt.le]]
    exact (hb _ _).1
  · intro i
    unfold state
    rw [dite_eq_left (show i.val+1 ≤ k from i.isLt)]
  · exact fun i => (hb _ _).2.1
  · exact fun i => (hb _ _).2.2.1
end
end TokenProof
