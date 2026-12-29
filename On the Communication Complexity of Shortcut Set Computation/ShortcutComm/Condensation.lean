import ShortcutComm.TwoHop

/-! The public representatives of Appendix B.1. The ambient vertex type
does not shrink. Vertices other than representatives are isolated. -/

namespace ShortcutComm.SCC
noncomputable section
variable {V : Type} {G A B : Graph V} {x y z : V} {f : V → V}

def cond (f : V → V) (G : Graph V) : Graph V :=
  fun a b => a ≠ b ∧ ∃ u v, G u v ∧ f u = a ∧ f v = b

theorem cond_sup (f : V → V) (A B : Graph V) :
    cond f A ⊔ cond f B = cond f (A ⊔ B) := by
  funext a b
  apply propext
  constructor
  · rintro (⟨hn,u,v,e,hu,hv⟩ | ⟨hn,u,v,e,hu,hv⟩)
    · exact ⟨hn,u,v,.inl e,hu,hv⟩
    · exact ⟨hn,u,v,.inr e,hu,hv⟩
  · rintro ⟨hn,u,v,e | e,hu,hv⟩
    · exact .inl ⟨hn,u,v,e,hu,hv⟩
    · exact .inr ⟨hn,u,v,e,hu,hv⟩

theorem cond_mono (f : V → V) (h : A ≤ B) : cond f A ≤ cond f B := by
  rintro a b ⟨hn,u,v,e,hu,hv⟩
  exact ⟨hn,u,v,h u v e,hu,hv⟩

structure Represents (G : Graph V) (f : V → V) : Prop where
  fixed : ∀ x, f (f x) = f x
  into : ∀ x, Reach G x (f x)
  fromRep : ∀ x, Reach G (f x) x

theorem Represents.sound (h : Represents G f) : cond f G ≤ Reach G := by
  rintro a b ⟨_,u,v,e,rfl,rfl⟩
  exact (h.fromRep u).trans ((Reach.edge e).trans (h.into v))

theorem project (f : V → V) (w : Reach G x y) : Reach (cond f G) (f x) (f y) := by
  obtain ⟨k,p⟩ := w
  induction p with
  | nil => exact .refl _
  | @cons x u y _ e _ ih =>
    by_cases he : f x = f u
    · rw [he]; exact ih
    · exact (Reach.edge (G := cond f G) ⟨he,x,u,e,rfl,rfl⟩).trans ih

structure Partition (G : Graph V) (f : V → V) : Prop extends Represents G f where
  dag : DAG (cond f G)

theorem Partition.same (h : Partition G f) (x y : V) :
    f x = f y ↔ Reach G x y ∧ Reach G y x := by
  constructor
  · intro e
    exact ⟨(h.into x).trans (e.symm ▸ h.fromRep y),
      (h.into y).trans (e ▸ h.fromRep x)⟩
  · rintro ⟨a,b⟩
    exact h.dag.antisymm (project f a) (project f b)

theorem rank_mono {r : V → ℕ} (h : ∀ a b, G a b → r b < r a)
    (w : Reach G x y) : r y ≤ r x := by
  obtain ⟨_,w⟩ := w
  induction w with
  | nil => exact le_rfl
  | cons e _ ih => exact le_trans ih (le_of_lt (h _ _ e))

theorem dag_of_rank {r : V → ℕ} (h : ∀ a b, G a b → r b < r a) : DAG G :=
  fun a b e w => Nat.not_le_of_lt (h a b e) (rank_mono h w)

variable [Fintype V] [DecidableEq V]

def others (f : V → V) : Finset V := Finset.univ.filter fun u => f u ≠ u

def stars (f : V → V) : Edges V :=
  (others f).image (fun u => (u,f u)) ∪ (others f).image (fun u => (f u,u))

theorem stars_card (f : V → V) : (stars f).card ≤ 2 * Fintype.card V := by
  rw [Nat.two_mul]
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add
    (le_trans Finset.card_image_le (Finset.card_le_univ _))
    (le_trans Finset.card_image_le (Finset.card_le_univ _)))

theorem stars_lt [Nonempty V] (h : Represents G f) : (stars f).card < 2 * Fintype.card V := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have ht : others f ≠ Finset.univ := by
    intro e
    have hm : f u ∈ others f := e.symm ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hm).2 (h.fixed u)
  have hs := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht)
  rw [Finset.card_univ] at hs
  rw [Nat.two_mul]
  exact lt_of_le_of_lt (Finset.card_union_le _ _) (Nat.add_lt_add
    (lt_of_le_of_lt Finset.card_image_le hs) (lt_of_le_of_lt Finset.card_image_le hs))

theorem stars_sound (h : Represents G f) : rel (stars f) ≤ Ahead G := by
  intro a b e
  rcases Finset.mem_union.mp e with e | e
  · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp e
    cases he
    exact ⟨Ne.symm (Finset.mem_filter.mp hu).2,h.into _⟩
  · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp e
    cases he
    exact ⟨(Finset.mem_filter.mp hu).2,h.fromRep _⟩

theorem into_star (f : V → V) (x : V) : Within (rel (stars f)) 1 x (f x) := by
  by_cases hx : f x = x
  · rw [hx]; exact ⟨0,by decide,.nil _⟩
  · exact ⟨1,le_rfl,.single (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩))⟩

theorem from_star (f : V → V) (x : V) : Within (rel (stars f)) 1 (f x) x := by
  by_cases hx : f x = x
  · rw [hx]; exact ⟨0,by decide,.nil _⟩
  · exact ⟨1,le_rfl,.single (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩))⟩

theorem diameter (h : Partition G f) (a : Reach G x y) (b : Reach G y x) :
    Within (rel (stars f)) 2 x y :=
  (into_star f x).append (((h.same x y).mpr ⟨a,b⟩).symm ▸ from_star f y)

variable {H : Graph V} {k D d : ℕ}

theorem lift_edge : cond f G ⊔ H ≤ Within (G ⊔ (H ⊔ rel (stars f))) 3 := by
  intro a b e
  have hs : rel (stars f) ≤ G ⊔ (H ⊔ rel (stars f)) := le_trans le_sup_right le_sup_right
  rcases e with ⟨_,u,v,e,rfl,rfl⟩ | e
  · have w := (Walk.single (G := G ⊔ (H ⊔ rel (stars f))) (.inl e)).within (le_refl 1)
    exact (((from_star f u).mono hs).append w).append ((into_star f v).mono hs)
  · exact ⟨1,by decide,.single (.inr (.inl e))⟩

theorem lift_walk (w : Walk (cond f G ⊔ H) x y k) :
    Within (G ⊔ (H ⊔ rel (stars f))) (3*k) x y := by
  induction w with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | @cons x u y k e _ ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (lift_edge _ _ e).append ih

theorem lift (h : Partition G f) (hv : Valid (cond f G) H d) (hd : 3*d+2 ≤ D) :
    Valid G (H ⊔ rel (stars f)) D := by
  refine ⟨sup_le (fun _ _ e => (hv.1 _ _ e).lift h.sound)
    (fun _ _ e => (stars_sound h.toRepresents _ _ e).2),?_⟩
  intro a b w
  obtain ⟨k,hk,p⟩ := hv.2 _ _ (project f w)
  have hs : rel (stars f) ≤ G ⊔ (H ⊔ rel (stars f)) := le_trans le_sup_right le_sup_right
  exact ((((into_star f a).mono hs).append (lift_walk p)).append
    ((from_star f b).mono hs)).weaken (by omega)

end
end ShortcutComm.SCC
