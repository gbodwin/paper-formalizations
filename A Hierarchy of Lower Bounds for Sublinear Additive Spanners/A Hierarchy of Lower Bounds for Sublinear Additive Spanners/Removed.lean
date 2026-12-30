import Excursion
import Full46
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (B : Basis V left right A d r) {f : ℕ → ℝ}

def splitMask := ∀ f g : X × Y → Prop, (∀ z, f z ∨ g z) → ∀ u v,
  B.mask (fun _ => True) u v → B.mask f u v ∨ B.mask g u v
def masked (g : X × Y → Prop) : Graph V where
  adj u v := B.mask g u v ∧ u ≠ v
  symm e := ⟨B.sym _ _ _ e.1,e.2.symm⟩
  noLoop _ e := e.2 rfl

theorem clean {g : X × Y → Prop} {u v : V} {n : ℕ} (w : Walk (B.mask g) u v n) :
    ∃ j ≤ n, Walk (masked B g).adj u v j := by
  induction w with
  | nil => exact ⟨_,le_rfl,.nil _⟩
  | @step x y e =>
    by_cases eq : x=y
    · exact ⟨0,by omega,by rw [eq];exact .nil _⟩
    exact ⟨_,le_rfl,.step ⟨e,eq⟩⟩
  | join _ _ i j =>
    obtain ⟨_,a,b⟩ := i
    obtain ⟨_,c,e⟩ := j
    exact ⟨_,Nat.add_le_add a c,b.join e⟩

theorem slow {g : X × Y → Prop} (z : ↥A) {n} (w : Walk (masked B g).adj
    (left z.val.1) (right z.val.2) n) : d+(if g z.val then 0 else 2*r)≤n :=
  B.gap _ z.val z.property _ (w.mono fun _ _ e => e.1)

theorem shortest {g : X × Y → Prop} (z : ↥A) (ok : g z.val) :
    Shortest (masked B g) (left z.val.1) (right z.val.2) d := by
  obtain ⟨j,e,w⟩ := clean B (B.safe _ _ z.property ok)
  have k := slow B z w
  obtain rfl : j=d := by omega
  exact ⟨w,fun _ p => (Nat.le_add_right _ _).trans (slow B z p)⟩

theorem edges (split : splitMask B) (hf : f d < ((d+2*r:ℕ):ℝ))
    {E : Finset (V × V)} (hE : Spanner (masked B fun _ => True) f E) : A.card ≤ E.card := by
  have force (q : ↥A) : ∃ e ∈ E, ¬B.mask (· ≠ q.val) e.1 e.2 := by
    by_contra! hh
    obtain ⟨m,w,l⟩ := hE.2 _ _ _ (shortest B (g:=fun _ => True) q trivial)
    have w' : Walk (B.mask (· ≠ q.val)) (left q.val.1) (right q.val.2) m := by
      apply w.mono
      rintro x y (h|h)
      · exact hh _ h
      exact B.sym _ _ _ (hh _ h)
    have k := B.gap (· ≠ q.val) _ q.property _ w'
    simp only [ne_eq,not_true_eq_false,ite_false] at k
    exact (not_le_of_gt (l.trans_lt hf)) (by exact_mod_cast k)
  choose g mem del using force
  let z : ↥A → ↥E := fun q => ⟨g q, mem q⟩
  have hz : Function.Injective z := by
    intro q p e
    have eq : g q = g p := congrArg Subtype.val e
    have h := (hE.1 (g q).1 (g q).2 (Or.inl (by simpa using mem q))).1
    by_contra ne
    have u (a : X × Y) : a≠q.val ∨ a≠p.val := by
      by_cases s : a=q.val
      · exact Or.inr fun k => ne (Subtype.ext (s.symm.trans k))
      exact Or.inl s
    have s := (split _ _ u _ _ h).resolve_left (del q)
    rw [eq] at s
    exact del p s
  simpa using Fintype.card_le_of_injective z hz
end Tower
end
