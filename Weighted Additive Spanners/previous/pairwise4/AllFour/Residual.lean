import AllFour.Scale
open Finset
namespace WA.Exec.Four
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}

def remaining (N : Network V) (P : Finset (V × V)) (H : Ed V) :=
  P.filter fun p => (request N H p.1 p.2).isSome

variable {P : Finset (V × V)} {p : V × V} {H : Ed V}

theorem remain_iff (sub : H ⊆ N.E) :
    p ∈ remaining N P H ↔ p ∈ P ∧ ¬OK N.real H (4*N.real.W) p := by
  rcases p with ⟨x,y⟩
  simp [remaining,← skip_iff sub]
  cases request N H x y <;> simp

theorem remain_eq (sub : H ⊆ N.E) :
    remaining N P H = leftOver N.real P H (4*N.real.W) := by
  ext p
  rw [remain_iff sub]
  simp [leftOver]

theorem remain_mono {A B : Ed V} (inc : A ⊆ B) (sub : B ⊆ N.E) :
    remaining N P B ⊆ remaining N P A := by
  intro p hp
  obtain ⟨mem,bad⟩ := (remain_iff sub).mp hp
  exact (remain_iff (inc.trans sub)).mpr ⟨mem,fun ok => bad (ok.mono inc le_rfl)⟩

end WA.Exec.Four
