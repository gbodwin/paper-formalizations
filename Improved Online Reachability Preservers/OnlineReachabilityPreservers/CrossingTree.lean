import OnlineReachabilityPreservers.CrossingEndpoint
import OnlineReachabilityPreservers.CascadeTree

/-! A fourth round of trimming counts paths incident to the endpoints
of a three-step fan instead of counting the endpoints alone. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Cascade Finset
local notation "Before" => SourceAudit.BeforeIn

variable {n p D L k r : ℕ} {rows src : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)} {J : Type*} [Fintype J] [LinearOrder J]

/-- Each step that survives the extra round ends at a vertex with
D choices of a further path other than the one just used. -/
def Tail (E : Fin p → Fin n → Fin n → Prop) (D L : ℕ)
    (i : Fin p) (x y : Fin n) : Prop :=
  E i x y ∧ Fan E D L (fun _ => True) y

theorem fourth_root (pieces : J → List (Fin n)) (ss : ∀ i, (pieces i).Nodup)
    (parent : J → Fin p)
    (dis : ∀ ⦃i j x⦄, parent i = parent j → x ∈ pieces i → x ∈ pieces j → i = j)
    (E : Fin p → Fin n → Fin n → Prop)
    (leg : ∀ ⦃j x y⦄, Before pieces j x y → E (parent j) x y)
    (big : 4*(Fintype.card J*L+n*D) < ∑ i, (pieces i).length) :
    let P := Tail E D L
    ∃ x, Fan P D L (Fan P D L (Fan P D L (fun _ => True))) x := by
  obtain ⟨out,sub,mass,last⟩ := advance pieces ss parent dis E leg (fun _ => True) (by simp) D L
  refine root out (fun i => (sub i).nodup (ss i)) parent
    (fun {i j _} e a b => dis e ((sub i).subset a) ((sub j).subset b)) _ ?_ (by omega)
  intro i x y step
  exact ⟨leg (listBefore_of_sublist (ss i) (sub i) step),last i _ step.2.1⟩

theorem fourth_tree (h : Core rows src k) (budget : 2*r+7 ≤ k) (hp : 0 < p)
    {x : Fin n} (pos : 0 < L)
    (seed : let P := Tail (Leg rows src T r) D L
            Fan P D L (Fan P D L (Fan P D L (fun _ => True))) x) :
    (D*L)^3*D ≤ p := by
  obtain ⟨i,first⟩ := seed ⟨0,hp⟩
  choose y fy using fun a => (first a).2
  choose j second using fun a b => (fy a b).2 (i a)
  choose z fz using fun a b c => (second a b c).2
  choose m third using fun a b c d => (fz a b c d).2 (j a b c)
  choose t ft using fun a b c d e => (third a b c d e).2
  choose g fourth using fun a b c d e f => (ft a b c d e f).1.2 (m a b c d e)
  let finish : (Fin D × Fin L) × (Fin D × Fin L) × (Fin D × Fin L) × Fin D → Fin p :=
    fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,l⟩ => g a b c d e f l
  have chain (a b c d e f) : Chain rows src T r (i a) (j a b c) (m a b c d e)
      x (y a b) (z a b c d) (t a b c d e f) :=
    ⟨(second a b c).1,(third a b c d e).1,(fy a b).1.1,(fz a b c d).1.1,(ft a b c d e f).1.1⟩
  have hit (a b c d e f l) :
      m a b c d e ≠ g a b c d e f l ∧ (T (g a b c d e f l)).Nonempty ∧
      t a b c d e f ∈ rows (g a b c d e f l) := by
    obtain ⟨ne,F,leg⟩ := fourth a b c d e f l
    have step := (leg ⟨0,pos⟩).1
    exact ⟨ne,step.live,step.step.1⟩
  have inj : Function.Injective finish := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,l⟩ ⟨⟨a',b'⟩,⟨c',d'⟩,⟨e',f'⟩,l'⟩ same
    change g a b c d e f l = g a' b' c' d' e' f' l' at same
    obtain ⟨one,live,left⟩ := hit a b c d e f l
    obtain ⟨two,_,right⟩ := hit a' b' c' d' e' f' l'
    rw [← same] at two right
    have other := chain a' b' c' d' e' f'
    have eq := (chain a b c d e f).fourth_unique h budget other one two live left right
    rw [← eq] at other
    obtain ⟨ai,by',cj,dz,em⟩ := (chain a b c d e f).unique h (by omega) other
    obtain rfl := i.injective ai
    obtain rfl := (y a).injective by'
    obtain rfl := (j a b).injective cj
    obtain rfl := (z a b c).injective dz
    obtain rfl := (m a b c d).injective em
    obtain rfl := (t a b c d e).injective eq
    rw [(g a b c d e f).injective same]
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_succ,pow_zero,one_mul,mul_assoc] using
    Fintype.card_le_of_injective finish inj

end OnlineReachabilityPreservers.Crossing
