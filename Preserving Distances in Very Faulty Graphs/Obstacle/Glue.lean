import Obstacle.Bind
import Obstacle.Sphere
namespace VeryFaulty.Unit.AB
open Identify Finset Sum
variable {V I J R : Type} {d e m L g β : ℕ} {X : I → V} {Y : J → V}
    {H : (R → Bool) → Edges V} {x : R → I} {y : R → J}

theorem pad [DecidableEq V] (B : Type) [DecidableEq B] (h : Code H X Y x y L g) :
    Code (fun b => lift (inl : V → V ⊕ B) (H b)) (fun i => inl (X i))
      (fun j => inl (Y j)) x y L g := by
  let f := (inl : V → V ⊕ B)
  have pull {U : Edges V} {a c : V} {n : ℕ}
      (p : Walk (lift f U) one (f a) (f c) n) : Walk U one a c n := by
    apply walk_map p (Sum.elim id (fun _ => a))
    intro s t he
    obtain ⟨⟨b,c⟩,hbc,eq⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hbc
  exact ⟨fun b => cleanLift ⟨f,inl_injective⟩ (h.clean b),
    fun b i j n p => h.sep b i j n (pull p),
    fun b r hb => walk_map (h.yes b r hb) f (fun _ _ h => lift_mem _ h),
    fun b r hb n p => h.no b r hb n (pull p)⟩

theorem onLift {A : Type} [DecidableEq A] [Fintype V] {f : V → A} {Z : A → Prop}
    (a : On (lift f univ) Z) (K : Edges V) : On (lift f K) Z := by
  intro x y e
  exact a (image_mono _ (subset_univ _) e)

theorem glue [Fintype V] [Fintype I] [Fintype J] [Fintype R] [DecidableEq V]
    (hx : Function.Injective X) (hy : Function.Injective Y) (ne : ∀ i j, X i ≠ Y j)
    (h : Code H X Y x y L g) (hg : 2*β < g) (hd : 0 < d) (he : 0 < e)
    (hi : Fintype.card I*g ≤ d) (hj : Fintype.card J ≤ e*m) (hm : m*g < e) :
    ∃ Z : OracleFamily, Fintype.card Z.V ≤ Fintype.card V + 4*d^2 + 10*e^3 ∧
      Z.Requires β (Fintype.card R) := by
  let _ : DecidableEq (Vertex d) := Classical.typeDecidableEq _
  let _ : DecidableEq (W he) := Classical.typeDecidableEq _
  obtain ⟨u,su,hu⟩ := sites (show 0<g by omega) hi
  obtain ⟨v,hv,bnd,space⟩ := grid (by omega) hj hm he
  obtain ⟨M,hon⟩ := layout hu hv hx hy ne (univ : Edges V)
  obtain ⟨Z,sz,hz⟩ := lower M hd su bnd space
    (fun b => onLift hon (H b))
    (pad (Vertex d ⊕ W he) h) hg
  refine ⟨Z,?_,hz⟩
  rw [sz]
  rw [Fintype.card_sum,Fintype.card_sum]
  have := size2 he
  have := Identify.size hd
  nlinarith
end VeryFaulty.Unit.AB
