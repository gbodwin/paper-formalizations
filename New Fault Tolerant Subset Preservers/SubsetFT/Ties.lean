import SubsetFT.Single

namespace SubsetFT
open Std Scale

/-- Refine the cost by hop count, so even zero-cost arcs strictly increase it. -/
structure Refined (A : Type) where
  cost : A
  hops : Nat
deriving Repr

variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
instance : Zero (Refined A) := ⟨⟨0,0⟩⟩
instance : Add (Refined A) := ⟨fun a b => ⟨a.cost+b.cost,a.hops+b.hops⟩⟩
instance : LE (Refined A) := ⟨fun a b =>
  a.cost ≤ b.cost ∧ (b.cost ≤ a.cost → a.hops ≤ b.hops)⟩

instance : Scale (Refined A) where
  le_refl := fun a => ⟨le_refl _,fun _ => Nat.le_refl _⟩
  le_trans := fun _ _ _ h k => ⟨le_trans h.1 k.1,fun z =>
    Nat.le_trans (h.2 (le_trans k.1 z)) (k.2 (le_trans z h.1))⟩
  le_antisymm := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h k
    have ha : a = b := le_antisymm h.1 k.1
    have hi : i = j := Nat.le_antisymm (h.2 k.1) (k.2 h.1)
    rw [ha,hi]
  le_total := by
    intro a b
    by_cases h : a.cost ≤ b.cost
    · by_cases k : b.cost ≤ a.cost
      · cases Nat.le_total a.hops b.hops with
        | inl e => exact .inl ⟨h,fun _ => e⟩
        | inr e => exact .inr ⟨k,fun _ => e⟩
      · exact .inl ⟨h,fun e => False.elim (k e)⟩
    · exact .inr ⟨le_total.resolve_left h,fun e => False.elim (h e)⟩
  add_zero := by
    rintro ⟨a,i⟩
    change Refined.mk (a+0) (i+0) = _
    rw [add_zero]; rfl
  comm := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    change Refined.mk (a+b) (i+j) = _
    rw [comm,Nat.add_comm]; rfl
  assoc := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,k⟩
    change Refined.mk (a+b+c) (i+j+k) = _
    rw [assoc,Nat.add_assoc]; rfl
  shift := by
    intro a b c
    exact ⟨fun h => ⟨(shift _ _ _).mp h.1,fun k =>
      Nat.le_of_add_le_add_right (h.2 ((shift _ _ _).mpr k))⟩,
      fun h => ⟨(shift _ _ _).mpr h.1,fun k =>
        Nat.add_le_add_right (h.2 ((shift _ _ _).mp k)) _⟩⟩

variable {n : Nat} {w : Cost n A} {G H : Rel n} {d : Bool} {s t : Fin n}
def refineCost (w : Cost n A) : Cost n (Refined A) := fun u v => ⟨w u v,1⟩

omit [Scale A] [LE A] in
theorem Walk.lift {a} (p : Walk G w s t a) :
    ∃ b, Walk G (refineCost w) s t b ∧ b.cost = a := by
  induction p with
  | nil => exact ⟨0,.nil,rfl⟩
  | step _ e ih =>
    obtain ⟨_,r,rfl⟩ := ih
    exact ⟨_,.step r e,rfl⟩

omit [Scale A] [LE A] in
theorem Walk.drop {a} (p : Walk G (refineCost w) s t a) : Walk G w s t a.cost := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact .step ih e

theorem Preserves.drop {P : Rel n} {F : Fault n → Prop}
    (h : Preserves G H (refineCost w) P F) : Preserves G H w P F := by
  apply preserves_of_route h.1
  rintro f hf u v hp b ⟨c,q,hc⟩
  obtain ⟨z,r,rfl⟩ := q.lift
  obtain ⟨a,p,ha⟩ := (h.2 _ hf _ _ hp z).mp ⟨_,r,le_refl _⟩
  exact ⟨_,p.drop,le_trans ha.1 hc⟩

def Nonnegative (G : Rel n) (w : Cost n A) := ∀ ⦃a b⦄, G a b → 0 ≤ w a b

theorem single_nonnegative (nn : Nonnegative G w) (simple : ∀ a, ¬G a a)
    (mode : Mode d G w) (s t : Fin n) :
    ∃ H, (d = false → Symm H) ∧ AtMost d H (7*n) ∧
      Preserves G H w (onePair s t) (General d) := by
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  have m : Mode d G (refineCost w) := ⟨mode.1,fun h =>
    ⟨(mode.2 h).1,fun a b => by simp [refineCost,(mode.2 h).2 a b]⟩⟩
  obtain ⟨H,u,v,p⟩ := linear pos simple m s t
  exact ⟨H,u,v,p.drop⟩

/-- Both ordered demands, with both diagonal queries included. -/
theorem two_terminals (nn : Nonnegative G w) (simple : ∀ a, ¬G a a)
    (mode : Mode d G w) (s t : Fin n) :
    ∃ H, (d = false → Symm H) ∧ AtMost d H (14*n) ∧
      Preserves G H w (productPairs [s,t] [s,t]) (General d) := by
  obtain ⟨H,u,⟨L,hL,nL⟩,p⟩ := single_nonnegative nn simple mode s t
  obtain ⟨J,v,⟨M,hM,nM⟩,q⟩ := single_nonnegative nn simple mode t s
  let K : Rel n := fun x y => H x y ∨ J x y
  have sub : Sub K G := fun _ _ e => e.elim (fun h => p.1 h) (fun h => q.1 h)
  refine ⟨K,fun hd _ _ e => e.imp (fun h => u hd h) (fun h => v hd h),
    ⟨L ++ M,?_,by rw [List.length_append]; omega⟩,preserves_of_route sub ?_⟩
  · intro a b e
    rcases e with h|h
    · exact (hL h).imp (List.mem_append_left _) (fun k => ⟨k.1,List.mem_append_left _ k.2⟩)
    · exact (hM h).imp (List.mem_append_right _) (fun k => ⟨k.1,List.mem_append_right _ k.2⟩)
  intro f hf x y demand b h
  have diag : ∀ z, Within (cut G f) w z z b → Within (cut K f) w z z b := by
    rintro z ⟨c,r,hc⟩
    have nonnegWalk : ∀ {z2 c}, Walk (cut G f) w z z2 c → 0 ≤ c := by
      intro z2 c walk
      induction walk with
      | nil => exact le_refl _
      | step _ e ih => exact le_trans ih (grow (nn e.1))
    have hz := nonnegWalk r
    exact ⟨0,.nil,le_trans hz hc⟩
  simp [productPairs] at demand
  rcases demand with ⟨rfl|rfl,rfl|rfl⟩
  · exact diag _ h
  · obtain ⟨_,r,k⟩ := (p.2 _ hf _ _ ⟨rfl,rfl⟩ _).mp h
    exact ⟨_,r.mono (fun _ _ e => ⟨.inl e.1,e.2⟩),k⟩
  · obtain ⟨_,r,k⟩ := (q.2 _ hf _ _ ⟨rfl,rfl⟩ _).mp h
    exact ⟨_,r.mono (fun _ _ e => ⟨.inr e.1,e.2⟩),k⟩
  · exact diag _ h
end SubsetFT
