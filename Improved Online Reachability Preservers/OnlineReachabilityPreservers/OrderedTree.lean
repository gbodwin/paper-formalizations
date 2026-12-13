import OnlineReachabilityPreservers.OrderedFan
import OnlineReachabilityPreservers.OrderedUnique

/-! Three rounds of trimming suffice to find a root with many
three-step routes. None of these routes can have a common endpoint. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p D L k h : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {J : Type*} [Fintype J] [LinearOrder J]

theorem root (pieces : J → List (Fin n)) (ss : ∀ i, (pieces i).Nodup)
    (parent : J → Fin p) (mono : Monotone parent)
    (dis : ∀ ⦃i j x⦄, parent i = parent j → x ∈ pieces i → x ∈ pieces j → i = j)
    (E : Fin p → Fin n → Fin n → Prop)
    (leg : ∀ ⦃j x y⦄, Before pieces j x y → E (parent j) x y)
    (big : 3*(Fintype.card J*L+n*D) < ∑ i, (pieces i).length) :
    ∃ i x, Fan E D L (Fan E D L (Fan E D L (fun _ _ => True))) i x := by
  have extend {out : J → List (Fin n)} (sub : ∀ i, (out i).Sublist (pieces i))
      (P : Fin p → Fin n → Prop) (all : ∀ i x, x ∈ out i → P (parent i) x) :=
    advance out (fun i => (sub i).nodup (ss i)) parent mono
      (fun {i j _} e a b => dis e ((sub i).subset a) ((sub j).subset b)) E
      (fun {j _ _} step => leg (listBefore_of_sublist (ss j) (sub j) step)) P all D L
  obtain ⟨A,a,ea,pa⟩ := extend (out := pieces) (fun _ => .refl _) (fun _ _ => True) (by simp)
  obtain ⟨B,b,eb,pb⟩ := extend a _ pa
  obtain ⟨C,c,ec,pc⟩ := extend (fun i => (b i).trans (a i)) _ pb
  have positive : 0 < ∑ i, (C i).length := by omega
  obtain ⟨⟨j,x⟩,mem⟩ := card_pos.mp ((pieceIncidences_card
    (fun i => (c i).nodup ((b i).nodup ((a i).nodup (ss i)))) univ).symm ▸ positive)
  exact ⟨_,x,pc j x (mem_pieceIncidences.mp mem).2⟩

theorem tree (base : Base rows kept k) (budget : 2*h+6 ≤ k)
    {s : Fin p} {x : Fin n}
    (seed : Fan (Leg rows mid kept h) D L
      (Fan (Leg rows mid kept h) D L (Fan (Leg rows mid kept h) D L (fun _ _ => True))) s x) :
    (D*L)^3 ≤ n := by
  obtain ⟨i,first⟩ := seed
  choose y fy using fun a => (first a).2
  choose j second using fun a b => (fy a b).2
  choose z fz using fun a b c => (second a b c).2
  choose m third using fun a b c d => (fz a b c d).2
  choose t ft using fun a b c d e => (third a b c d e).2
  let finish : (Fin D × Fin L) × (Fin D × Fin L) × (Fin D × Fin L) → Fin n :=
    fun ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ => t a b c d e f
  have chain (a b c d e f) : Chain rows mid kept h (i a) (j a b c) (m a b c d e)
      x (y a b) (z a b c d) (t a b c d e f) :=
    ⟨(second a b c).1.ne',(third a b c d e).1,(fy a b).1,(fz a b c d).1,(ft a b c d e f).1.step⟩
  have inj : Function.Injective finish := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ ⟨⟨a',b'⟩,⟨c',d'⟩,e',f'⟩ same
    change t a b c d e f = t a' b' c' d' e' f' at same
    have right := chain a' b' c' d' e' f'
    rw [← same] at right
    obtain ⟨ai,by',cj,dz,em⟩ := (chain a b c d e f).unique base budget right
    obtain rfl := i.injective ai
    obtain rfl := (y a).injective by'
    obtain rfl := (j a b).injective cj
    obtain rfl := (z a b c).injective dz
    obtain rfl := (m a b c d).injective em
    rw [(t a b c d e).injective same]
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_succ,pow_zero,one_mul,mul_assoc] using
    Fintype.card_le_of_injective finish inj

end OnlineReachabilityPreservers.OrderedExpansion
