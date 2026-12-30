import DPShift
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {s : Scale R} {f : V × V → R}

theorem common {X : Type} (u : DenseScale s) (P : X → R → Prop)
    (a : ∀ x, ∃ r, ¬s.le r s.zero ∧ ∀ q, s.le q r → P x q) (L : List X) :
    ∃ r, ¬s.le r s.zero ∧ ∀ q, s.le q r → ∀ x∈L, P x q := by
  induction L with
  | nil =>
    obtain ⟨v,i⟩ := u.unit
    exact ⟨v,i,by simp⟩
  | cons e l ih =>
    obtain ⟨v,i,j⟩ := a e
    obtain ⟨w,g,h⟩ := ih
    have pick : ∃ z, ¬s.le z s.zero ∧ s.le z v ∧ s.le z w := by
      rcases s.total v w with k|k
      · exact ⟨v,i,s.refl _,k⟩
      exact ⟨w,g,k,s.refl _⟩
    obtain ⟨z,r,t,m⟩ := pick
    refine ⟨z,r,fun q b x y => ?_⟩
    rcases List.mem_cons.mp y with rfl|p
    · exact j q (s.trans b t)
    exact h q (s.trans b m) x p

theorem rise (u : DenseScale s) {q : R} (t : ¬s.le q s.zero) (l : List (V × V)) :
    s.le (cost s f l) (cost s (shift s f q) l) := by
  induction l with
  | nil => exact s.refl _
  | cons e l ih =>
    have a := (s.preAdd (f e) _ _).mpr ((s.total _ _).resolve_right t)
    rw [u.comm (f e) s.zero,s.left] at a
    exact s.trans ((s.postAdd _ _ _).mpr a) ((s.preAdd _ _ _).mpr ih)

theorem refinePrices (u : DenseScale s) (nn : ∀ e∈G, s.le s.zero (f e)) :
    ∃ g, Positive (prices s g) G ∧ ∀ H D, H.Sublist G →
      Preserves (prices s g) G H D → Preserves (prices s f) G H D := by
  let L := words G G.length
  let P := fun (l : List (V × V)) (q : R) =>
    ∀ m∈L, s.le (cost s f m) (cost s (shift s f q) l) → s.le (cost s f m) (cost s f l)
  have all : ∀ l, ∃ r, ¬s.le r s.zero ∧ ∀ q, s.le q r → P l q := by
    intro l
    apply common u (fun m q => s.le (cost s f m) (cost s (shift s f q) l) →
      s.le (cost s f m) (cost s f l)) _ L
    intro m
    by_cases t : s.le (cost s f m) (cost s f l)
    · obtain ⟨v,i⟩ := u.unit
      exact ⟨v,i,fun _ _ _ => t⟩
    obtain ⟨v,i,j⟩ := smallPair (l:=l) (f:=f) u t rfl
    exact ⟨v,i,fun q b a => False.elim (j q b a)⟩
  obtain ⟨q,t,j⟩ := common u P all L
  refine ⟨shift s f q,?_,?_⟩
  · intro e a b
    change s.le (s.add (s.add (f e) q) s.zero) s.zero at b
    rw [u.comm _ s.zero,s.left] at b
    have k := (s.postAdd q _ _).mpr (nn e a)
    rw [s.left] at k
    exact t (s.trans k b)
  intro H D subg h d i l p
  obtain ⟨v,a,b,c⟩ := p.trim (stablePrices s f nn)
  obtain ⟨m,z,w⟩ := h d i v a
  obtain ⟨e,o,r,g⟩ := z.trim (stablePrices s f (fun x hx => nn x (subg.subset hx)))
  have eG := List.Subset.trans o.subset subg.subset
  have le := s.trans g (s.trans (rise (f:=f) u t m) w)
  have k := j q (s.refl _) v (inWords a.subset (b.length_le_of_subset a.subset))
    e (inWords eG (r.length_le_of_subset eG)) le
  exact ⟨e,o,s.trans k c⟩

end Bridge.Clean.Distance
