import Hierarchy.Family
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! No running-time restriction on the distance decoder. A missing
answer denotes infinity. The stretch requirement is imposed only for
finite distances. Each undirected spanner edge may be stored either way. -/
set_option autoImplicit false
namespace Hierarchy
open Fintype
variable {P Q V : Type} {d t : ℕ}

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  noLoop : ∀ x, ¬adj x x

def Shortest (G : Graph V) (x y : V) (n : ℕ) :=
  Walk G.adj x y n ∧ ∀ m, Walk G.adj x y m → n ≤ m

def arc (E : Finset (V × V)) (x y : V) := (x,y) ∈ E ∨ (y,x) ∈ E

def Spanner (G : Graph V) (f : ℕ → ℝ) (E : Finset (V × V)) :=
  (∀ x y, arc E x y → G.adj x y) ∧
  ∀ x y n, Shortest G x y n → ∃ m, Walk (arc E) x y m ∧ (m : ℝ) ≤ f n

abbrev Bits (s : ℕ) := Fin s → Bool

structure Oracle (V : Type) (f : ℕ → ℝ) (s : ℕ) where
  encode : Graph V → Bits s
  decode : Bits s → V → V → Option ℝ
  sound : ∀ G x y a, decode (encode G) x y = some a →
    ∃ n, Walk G.adj x y n ∧ (n : ℝ) ≤ a
  stretch : ∀ G x y n, Shortest G x y n →
    ∃ a, decode (encode G) x y = some a ∧ a ≤ f n

namespace Block
variable (B : Block P Q V d t) {f : ℕ → ℝ}

def masked (A : Q → Prop) : Graph V := ⟨B.graph A, B.symm A, B.loopless A⟩

theorem shortest {A : Q → Prop} {q : Q} (h : A q) :
    Shortest (B.masked A) (B.atPort q false) (B.atPort q true) d :=
  ⟨B.exactWalk h, fun _ w => B.lower w⟩

theorem forced (hf : f d < ((d+2*t : ℕ) : ℝ)) {E : Finset (V × V)}
    (hE : Spanner (B.masked fun _ => True) f E) (q : Q) :
    ∃ e ∈ E, ¬B.graph (· ≠ q) e.1 e.2 := by
  by_contra! hh
  obtain ⟨m,w,l⟩ := hE.2 _ _ _ (B.shortest (q := q) (A := fun _ => True) trivial)
  have w' : Walk (B.graph (· ≠ q)) (B.atPort q false) (B.atPort q true) m := by
    apply w.mono
    rintro x y (h|h)
    · exact hh _ h
    · exact B.symm _ (hh _ h)
  have h := B.gap (q := q) (fun h => h rfl) w'
  exact (not_le_of_gt (l.trans_lt hf)) (by exact_mod_cast h)

theorem oneOwner {q p : Q} {x y : V} (e : B.full x y)
    (h : ¬B.graph (· ≠ q) x y) (g : ¬B.graph (· ≠ p) x y) : q = p := by
  have aux : ∀ a b, B.edge a b → (∀ A, B.keep A a b → B.graph A x y) → q = p := by
    intro a b he hg
    have mark : ∀ u : Q, ¬B.graph (· ≠ u) x y → B.mark u a b := by
      intro u hn
      by_contra hm
      exact hn (hg _ ⟨he, fun v hv eq => hm (eq ▸ hv)⟩)
    exact B.exclusive _ _ _ _ (mark q h) (mark p g)
  rcases e with e|e
  · exact aux _ _ e.1 fun _ => Or.inl
  · exact aux _ _ e.1 fun _ => Or.inr

theorem edgeBound [Fintype Q] (hf : f d < ((d+2*t : ℕ) : ℝ)) {E : Finset (V × V)}
    (hE : Spanner (B.masked fun _ => True) f E) : card Q ≤ E.card := by
  classical
  choose g mem del using B.forced hf hE
  let z : Q → E := fun q => ⟨g q, mem q⟩
  have hz : Function.Injective z := by
    intro q p e
    have eq : g q = g p := congrArg Subtype.val e
    have h : B.full (g q).1 (g q).2 := hE.1 _ _ (Or.inl (by simpa using mem q))
    exact B.oneOwner h (del q) (by rw [eq]; exact del p)
  simpa using Fintype.card_le_of_injective z hz

def sample (b : Q → Bool) := B.masked (fun q => b q = true)

theorem distinct {s : ℕ} (O : Oracle V f s) (hf : f d < ((d+2*t : ℕ) : ℝ)) :
    Function.Injective (fun b => O.encode (B.sample b)) := by
  have transfer : ∀ (a b : Q → Bool), O.encode (B.sample a) = O.encode (B.sample b) →
      ∀ q, a q = true → b q = true := by
    intro a b e q ha
    obtain ⟨v,hv,hu⟩ := O.stretch (B.sample a) _ _ _ (B.shortest (q := q) ha)
    rw [e] at hv
    obtain ⟨n,w,l⟩ := O.sound _ _ _ _ hv
    by_contra hn
    have h := B.gap (A := fun p => b p = true) (q := q) hn w
    exact (not_le_of_gt ((l.trans hu).trans_lt hf)) (by exact_mod_cast h)
  intro a b e
  funext q
  exact Bool.eq_iff_iff.mpr ⟨transfer _ _ e q, transfer _ _ e.symm q⟩

include B in
theorem bitBound [Fintype Q] {s : ℕ} (O : Oracle V f s)
    (hf : f d < ((d+2*t : ℕ) : ℝ)) : card Q ≤ s := by
  classical
  have h := card_le_of_injective _ (B.distinct O hf)
  simp only [Bits, card_fun, card_bool, card_fin] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end Block
end Hierarchy
