import SubsetFT.Compute

/-! Semantic cross-check. A forward list of vertices after the source defines
an exact weight. Vertex deletion is spelled out independently below. -/
namespace SubsetFT.Review
open Std Scale
variable {n : Nat} {s t : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

def without (G : Rel n) (x : Option (Fin n)) : Rel n :=
  fun i j => G i j ∧ some i ≠ x ∧ some j ≠ x

def route (G : Rel n) (w : Cost n A) (t : Fin n) : Fin n → List (Fin n) → A → Prop
  | s, [], a => s = t ∧ a = 0
  | s, y::ys, a => G s y ∧ ∃ b, route G w t y ys b ∧ a = w s y + b

def distance (G : Rel n) (w : Cost n A) (s t : Fin n) : Option A → Prop
  | none => ∀ l a, ¬route G w t s l a
  | some a => (∃ l, route G w t s l a) ∧ ∀ l b, route G w t s l b → a ≤ b

theorem list_to_walk {l a} (p : route G w t s l a) : Walk G w s t a := by
  induction l generalizing a s with
  | nil => simp [route] at p; obtain ⟨rfl,rfl⟩ := p; exact .nil
  | cons y ys ih =>
    rw [route] at p
    obtain ⟨e,b,q,rfl⟩ := p
    have first : Walk G w s y (w s y) := by
      simpa [zero_add] using Walk.step (Walk.nil (G := G) (w := w) (s := s)) e
    exact first.append (ih q)

theorem walk_to_list {a} (p : Walk G w s t a) : ∃ l, route G w t s l a := by
  suffices ∀ {z b}, Walk (rev G) (rev w) t z b → ∃ l, route G w t z l b from this p.flip
  intro z b q
  induction q with
  | nil => exact ⟨[],by simp [route]⟩
  | @step i j c _ e ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨i::l,?_⟩
    rw [route]
    exact ⟨e,c,h,comm _ _⟩

theorem same {s t} (nn : Nonnegative G w) (sub : Sub H G)
    (iff : ∀ b, Within G w s t b ↔ Within H w s t b) :
    ∃ d, distance G w s t d ∧ distance H w s t d := by
  by_cases h : ∃ a, Walk G w s t a
  · obtain ⟨a,p⟩ := h
    obtain ⟨_,q,_⟩ := p.lift
    have pos : Positive G (refineCost w) := fun _ _ e k => Nat.not_succ_le_zero 0 (k.2 (nn e))
    obtain ⟨d,best⟩ := shortest pos q
    have least : ∀ {b}, Walk G w s t b → d.cost ≤ b := by
      intro b u
      obtain ⟨_,v,rfl⟩ := u.lift
      exact (best.2 v).1
    obtain ⟨b,z,k⟩ := (iff _).mp ⟨_,best.1.drop,le_refl _⟩
    have eq := le_antisymm k (least (z.mono sub))
    subst b
    refine ⟨some d.cost,?_,?_⟩ <;> rw [distance]
    · exact ⟨walk_to_list best.1.drop,fun _ _ r => least (list_to_walk r)⟩
    · exact ⟨walk_to_list z,fun _ _ r => least ((list_to_walk r).mono sub)⟩
  · refine ⟨none,?_,?_⟩ <;> rw [distance]
    · exact fun _ _ r => h ⟨_,list_to_walk r⟩
    · exact fun _ _ r => h ⟨_,(list_to_walk r).mono sub⟩

def Checked (G H : Rel n) (w : Cost n A) (S T : Hit.V n) :=
  Sub H G ∧ ∀ (x : Option (Fin n)) s t, s ∈ S → t ∈ T →
    ∃ d, distance (without G x) w s t d ∧ distance (without H x) w s t d

theorem review {S T : Hit.V n} {F : Fault n → Prop} (nn : Nonnegative G w)
    (pr : Preserves G H w (productPairs S T) F)
    (no : F .ok) (one : ∀ x, F (.vertex x)) :
    Checked G H w S T := by
  refine ⟨pr.1,?_⟩
  intro x i j hi hj
  have eq : ∀ K : Rel n, without K x = cut K (Rect.localFault x) := by
    intro K
    funext u v
    apply propext
    cases x <;> simp [without,cut,Rect.localFault,live]
  rw [eq,eq]
  exact same (fun _ _ e => nn e.1) (fun _ _ e => ⟨pr.1 e.1,e.2⟩)
    (pr.2 _ (by cases x; exact no; exact one _) i j ⟨hi,hj⟩)

theorem check14 (nn : Nonnegative G w) (simple : ∀ a, ¬G a a) (sym : MetricSymm G w)
    (S : Hit.V n) (nd : S.Nodup) :
    ∃ H, Symm H ∧ AtMost false H (320*n*S.length*(5+height n)) ∧ Checked G H w S S := by
  obtain ⟨J,sy,small,ok⟩ := Windows.theorem14 nn simple sym S nd
  exact ⟨J,sy,small,review nn ok (.inl trivial) (fun _ => .inl rfl)⟩

open Rect in
theorem checkRectangle {dir : Bool} (g : Matrix n) (S T : Hit.V n)
    (proof : Guarantee dir g S T) :
    Checked (rel g) (rel (result dir g S T)) (unit n) S T :=
  review (fun _ _ _ => Nat.zero_le _) proof.2.2.2 trivial (fun _ => rfl)
end SubsetFT.Review
