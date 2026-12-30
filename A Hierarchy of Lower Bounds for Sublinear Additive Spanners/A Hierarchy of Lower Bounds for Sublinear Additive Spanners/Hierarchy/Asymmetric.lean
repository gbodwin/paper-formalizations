import Hierarchy.ThinBox
import Hierarchy.HighBase
set_option autoImplicit false
namespace Hierarchy.Thin
open scoped Classical
open Fintype
noncomputable section
variable {V Q : Type} {a b m r : ℕ}

def combine (hm : 0 < m) (L : V → Label a m) (R : V → Label b m) :
    Encoding V (a+b) m where
  axis := Fin.addCases (fun _ => false) (fun _ => true)
  digit s x := if s then Fin.addCases (fun _ => ⟨0,hm⟩) (R x)
    else Fin.addCases (L x) (fun _ => ⟨0,hm⟩)

theorem tracks [Fintype V] (ask : Q → Bool → V) (endpoints : Finset V)
    (cover : ∀ q, ask q true ∈ endpoints) (hm : 0 < m)
    (hl : card V ≤ m^a) (hr : endpoints.card ≤ m^b) (r : ℕ) :
    Nonempty (Track ask (Seed (a+b) m) (Field (a+b) m r) r) := by
  obtain ⟨L⟩ : Nonempty (V ↪ Label a m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using hl)
  obtain ⟨R⟩ : Nonempty (endpoints ↪ Label b m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using hr)
  let T (x : V) := if h : x ∈ endpoints then R ⟨x,h⟩ else fun _ => ⟨0,hm⟩
  refine ⟨frame (combine hm L T) ask ?_ r hm⟩
  rintro (_|_) q x ⟨q',rfl⟩ e
  · apply L.injective
    funext i
    have h := congrFun e (Fin.castAdd b i)
    apply Fin.ext
    simpa [dir,combine] using h
  · apply congrArg Subtype.val (show (⟨ask q' true,cover q'⟩ : endpoints) =
        ⟨ask q true,cover q⟩ from ?_)
    apply R.injective
    funext i
    have h := congrFun e (Fin.natAdd a i)
    apply Fin.ext
    simpa [dir,combine,T,cover] using h

theorem seed_card (h m : ℕ) : card (Seed h m) = m^h*m^2 := by
  simp [Seed,Box,Axis]

theorem field_bound {h : ℕ} (hs : (r+2)^(2*h+2) ≤ m) :
    card (Field h m (r+1)) ≤ m^(h+3) := by
  have h1 := (show h+1 < 2^(h+1) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (show 2 ≤ r+2 by omega) _)
  have h2 : (r+2)^(h+1)*(h+1) ≤ m := by
    apply le_trans (Nat.mul_le_mul_left _ h1)
    rw [← pow_add,show h+1+(h+1) = 2*h+2 by omega]
    exact hs
  simp only [Field,Box,Axis,card_prod,card_fun,card_fin,mul_pow]
  apply le_trans _ (show m*m^(h+2) ≤ m^(h+3) by rw [← pow_succ'])
  apply le_trans _ (Nat.mul_le_mul_right (m^(h+2)) h2)
  exact le_of_eq (by ring)
end
end Hierarchy.Thin
