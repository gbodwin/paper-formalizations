import PathDiscrepancy.Paint

/-! An executable alternating palette, followed by a membership scan over
the disjoint blocks. No choice of an owner or search over seed assignments. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

def phaseAt (x : V) : List V → Bool
  | [] => false
  | y::ys => if x = y then true else !(phaseAt x ys)

theorem phase_alternates {p : List V} (nd : p.Nodup) :
    alternating (fun x => phaseAt x p) p := by
  induction p with
  | nil => exact .nil
  | cons x xs ih =>
    have fresh := (List.nodup_cons.mp nd).1
    have tail := ih nd.tail
    have swap : ∀ y ∈ xs, phaseAt y (x::xs) = (!(phaseAt y xs)) := by
      intro y hy
      have ne : y ≠ x := fun h => fresh (h ▸ hy)
      simp [phaseAt,ne]
    cases xs with
    | nil => exact .singleton _
    | cons y ys =>
      refine List.isChain_cons_cons.mpr ⟨?_,?_⟩
      · dsimp only
        rw [swap y (by simp)]
        simp [phaseAt]
      apply List.IsChain.imp_of_mem_imp _ tail
      intro a b ha hb ne
      dsimp only
      rw [swap a ha,swap b hb]
      exact fun e => ne (by simpa using e)

variable {B : Type*} [DecidableEq B]
def applyPhase (c d : Bool) := if c then d else !d

def palette (C : Finset B) (cols : B → Finset V) (d : B → V → Bool)
    (coin : B ⊕ V → Bool) (x : V) : Bool :=
  if x ∈ C.biUnion cols then
    decide (∃ b ∈ C, x ∈ cols b ∧ applyPhase (coin (.inl b)) (d b x) = true)
  else coin (.inr x)

theorem palette_spec (C : Finset B) (cols : B → Finset V) (d : B → V → Bool)
    (coin : B ⊕ V → Bool) (sep : ∀ b ∈ C, ∀ a ∈ C, b ≠ a → Disjoint (cols b) (cols a)) :
    (∀ b ∈ C, ∀ x ∈ cols b, sign (palette C cols d coin x) =
      sign (d b x) * sign (coin (.inl b))) ∧
    (∀ x ∉ C.biUnion cols, palette C cols d coin x = coin (.inr x)) := by
  refine ⟨?_,fun x hx => by simp [palette,hx]⟩
  intro b hb x hx
  have mem : x ∈ C.biUnion cols := mem_biUnion.mpr ⟨b,hb,hx⟩
  have eq : palette C cols d coin x = applyPhase (coin (.inl b)) (d b x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [palette,mem,↓reduceIte,decide_eq_true_eq]
    constructor
    · rintro ⟨a,ha,hxa,e⟩
      by_cases z : b = a
      · exact z.symm ▸ e
      exact (disjoint_left.mp (sep b hb a ha z) hx hxa).elim
    exact fun e => ⟨b,hb,hx,e⟩
  rw [eq]
  cases coin (.inl b) <;> cases d b x <;> decide

end PathDiscrepancy
