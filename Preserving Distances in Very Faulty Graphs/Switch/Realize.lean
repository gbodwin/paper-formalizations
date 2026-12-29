import Switch.Router
import Switch.Bypass
import Obstacle.Premise
namespace VeryFaulty.Unit.Switch
open Fintype Sum
set_option synthInstance.maxSize 8192

/-- A simple undirected n-vertex graph with m distinct terminal pairs.
For all bit patterns, exactly the assigned sets of the zero bits are removed. -/
def Realizes (n s t m g : ℕ) : Prop :=
  ∃ (V A B D : Type) (_ : Fintype V) (_ : Fintype A) (_ : Fintype B) (_ : Fintype D)
    (G : Edges V) (O : D → Edges V) (X : A → V) (Y : B → V) (x : D → A) (y : D → B) (l : ℕ),
    card V = n ∧ card A = s ∧ card B = t ∧ card D = m ∧
    Function.Injective X ∧ Function.Injective Y ∧ (∀ i j, X i ≠ Y j) ∧
    Function.Injective (fun r => (x r,y r)) ∧
    (∀ r, O r ⊆ G) ∧ (∀ r w, r ≠ w → Disjoint (O r) (O w)) ∧
    Code (pruning G O) X Y x y l g ∧
    ∀ z a b, Walk (pruning G O z) one (X a) (Y b) (l+g)

variable {V A B D : Type} [Fintype V] [Fintype A] [Fintype B] [Fintype D] {n l g : ℕ}

theorem realize {K : (D → Bool) → Edges V} {X : A → V} {Y : B → V} {x : D → A} {y : D → B}
    (hg : 0 < g) (size : card V ≤ n) (c : Code K X Y x y l g) (f : Fixed K)
    (a : Function.Injective X) (b : Function.Injective Y) (sep : ∀ i j, X i ≠ Y j)
    (path : ∀ z a b, Walk (K z) one (X a) (Y b) (l+g)) :
    Realizes n (card A) (card B) (card D) g := by
  classical
  have inj : Function.Injective (fun r => (x r,y r)) := by
    intro r w eq
    by_contra ne
    let z := fun i => decide (i = r)
    have p := c.yes z r (by simp [z])
    rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2] at p
    have := c.no z w (by simp [z,Ne.symm ne]) _ p
    omega
  obtain ⟨O,h,sub,dj⟩ := f.prune
  let W := Fin (n - card V)
  let i := (inl : V → V ⊕ W)
  have hi : Function.Injective i := inl_injective
  refine ⟨V ⊕ W,A,B,D,inferInstance,inferInstance,inferInstance,inferInstance,
    lift i (K (fun _ => true)),fun r => lift i (O r),fun s => i (X s),fun t => i (Y t),
    x,y,l,?_,rfl,rfl,rfl,hi.comp a,hi.comp b,fun s t eq => sep s t (hi eq),inj,
    fun r => Finset.image_mono _ (sub r),fun r w ne => AB.liftDisjoint hi (dj r w ne),?_,?_⟩
  · rw [card_sum,card_fin,Nat.add_sub_of_le size]
  · rw [← AB.liftPrune hi,← h]
    exact AB.pad W c
  · rw [← AB.liftPrune hi,← h]
    intro z u v
    exact walk_map (path z u v) i (fun _ _ e => Finset.mem_image.mpr ⟨_,e,rfl⟩)

abbrev Expanded (C R U I J S P : Type) (g t : ℕ) :=
  Bypass.N (Total C R U I J S P g) (Sq (U × I)) (Sq (U × J)) t

theorem construct {t : ℕ} {C R U I J S P : Type}
    [Fintype S] [Fintype P] [Fintype I] [Fintype J] [Fintype C] [Fintype R] [Fintype U]
    (M : Matching C R U) (F : Geometry R I J S P g) (hg : 0 < g)
    (ht : 0 < t) (fit : Gate.span (AB.dist g) g + g = t+1+1+(t+1))
    (hl : t+1+1 ≤ Gate.span (AB.dist g) g)
    (size : card (Expanded C R U I J S P g t) ≤ n) :
    Realizes n ((card U*card I)^2) ((card U*card J)^2)
      ((card C*card R*card I*card J)^2) g := by
  have a : Realizes n (card (Sq (U × I))) (card (Sq (U × J))) (card (Demand C R I J)) g := by
    apply realize hg size (Bypass.code (code M F hg) fit hl)
      (Bypass.fixed _ _ (fixed M F))
    · exact fun _ _ h => inl.inj (inl.inj (inl.inj (inl.inj (inl.inj h))))
    · exact fun _ _ h => inr.inj (inl.inj (inl.inj (inl.inj (inl.inj h))))
    · exact fun _ _ h => Sum.inl_ne_inr (inl.inj (inl.inj (inl.inj (inl.inj h))))
    · intro z u v
      rw [fit]
      exact Bypass.path _ _ _ ht u v
  simpa only [Sq,Demand,Datum,card_prod,sq,mul_assoc] using a
end VeryFaulty.Unit.Switch
