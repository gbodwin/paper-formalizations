import OnlineReachabilityPreservers.CornerComparison

/-! Fixing the colors of several labels relative to a single root. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}

abbrev Mask (n p : ℕ) := Finset (Fin p) × Finset (Fin n)
abbrev Palette (n p q : ℕ) := (Fin p → Fin q) × (Fin n → Fin q)

def boxOf (e : Point n p) (f : Palette n p q) : Mask n p :=
  (univ.filter (fun x => f.1 x = f.1 e.1), univ.filter (fun y => f.2 y = f.2 e.2))

def Away (e : Point n p) (T : Mask n p) : Prop := e.1 ∉ T.1 ∧ e.2 ∉ T.2

def width (T : Mask n p) : ℕ := T.1.card + T.2.card

theorem fixing {α : Type*} [Fintype α] [DecidableEq α] (D : Finset α) (x : α)
    (off : x ∉ D) (q : ℕ) :
    q^D.card * (univ.filter fun f : α → Fin q => ∀ y ∈ D, f y = f x).card ≤
      Fintype.card (α → Fin q) := by
  classical
  let A := univ.filter fun f : α → Fin q => ∀ y ∈ D, f y = f x
  let encode (z : (D → Fin q) × A) (i : α) : Fin q :=
    if h : i ∈ D then z.1 ⟨i,h⟩ else z.2.val i
  have inj : Function.Injective encode := by
    rintro ⟨u,f⟩ ⟨v,g⟩ same
    have eq (i : α) (hi : i ∉ D) : f.val i = g.val i := by
      simpa [encode,hi] using congrFun same i
    apply Prod.ext
    · funext i
      simpa [encode,i.property] using congrFun same i.val
    · apply Subtype.ext
      funext i
      by_cases on : i ∈ D
      · exact ((mem_filter.mp f.property).2 i on).trans
          ((eq x off).trans ((mem_filter.mp g.property).2 i on).symm)
      · exact eq i on
  simpa only [A,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective encode inj

end OnlineReachabilityPreservers.Comparison.Quill
