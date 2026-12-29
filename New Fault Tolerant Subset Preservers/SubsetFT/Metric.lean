import SubsetFT.Basic
namespace SubsetFT

/-- Ordered additive cost laws, stated explicitly to keep the library core-only. -/
class Scale (A : Type) [Zero A] [Add A] [LE A] extends Std.IsLinearOrder A where
  add_zero : ∀ a : A, a + 0 = a
  comm : ∀ a b : A, a+b = b+a
  assoc : ∀ a b c : A, a+b+c = a+(b+c)
  shift : ∀ a b c : A, a+c ≤ b+c ↔ a ≤ b

instance : Scale Nat where
  add_zero := Nat.add_zero
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  shift := by intros; omega

variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {n : Nat}
open Std Scale
theorem zero_add (a : A) : 0 + a = a := by rw [comm,add_zero]
theorem leftShift {a b c : A} : c+a ≤ c+b ↔ a ≤ b := by rw [comm c,comm c,shift]
theorem grow {a b : A} (h : 0 ≤ b) : a ≤ a+b := by
  simpa [add_zero] using (leftShift (c := a)).mpr h

def Positive (G : Rel n) (w : Cost n A) :=
  ∀ ⦃a b⦄, G a b → ¬w a b ≤ 0
def Best (G : Rel n) (w : Cost n A) (s t : Fin n) (b : A) :=
  Walk G w s t b ∧ ∀ ⦃c⦄, Walk G w s t c → b ≤ c

variable {G H : Rel n} {w : Cost n A} {s t u v : Fin n} {a b : A}

theorem nonneg (pos : Positive G w) (e : G u v) : 0 ≤ w u v :=
  le_total.resolve_left (pos e)

theorem Walk.append (p : Walk G w s t a) (q : Walk G w t v b) :
    Walk G w s v (a+b) := by
  induction q with
  | nil => rwa [add_zero]
  | step _ e ih => rw [← assoc]; exact .step ih e

theorem Walk.ge (p : Walk G w s t a) (pos : Positive G w) : 0 ≤ a := by
  induction p with
  | nil => exact le_refl _
  | step _ e ih => exact le_trans ih (grow (nonneg pos e))

theorem Best.left (h : Best G w s v (a+b)) (p : Walk G w s t a)
    (q : Walk G w t v b) : Best G w s t a :=
  ⟨p,fun _ r => (shift _ _ _).mp (h.2 (r.append q))⟩
theorem Best.right (h : Best G w s v (a+b)) (p : Walk G w s t a)
    (q : Walk G w t v b) : Best G w t v b :=
  ⟨q,fun _ r => leftShift.mp (h.2 (p.append r))⟩

theorem Best.unique (h : Best G w s t a) (k : Best G w s t b) : a = b :=
  le_antisymm (h.2 k.1) (k.2 h.1)

/-- Minimize over a finite union of possibly empty sets each having an
attained minimum when inhabited. -/
theorem minimum {I : Type} (l : List I) (R : I → A → Prop)
    (each : ∀ i, i ∈ l → ∀ c, R i c → ∃ d, R i d ∧ ∀ e, R i e → d ≤ e)
    (some : ∃ i, i ∈ l ∧ ∃ c, R i c) :
    ∃ i, i ∈ l ∧ ∃ d, R i d ∧ ∀ j, j ∈ l → ∀ e, R j e → d ≤ e := by
  induction l with
  | nil => simp at some
  | cons i l ih =>
    simp only [List.mem_cons] at some each ⊢
    by_cases tail : ∃ j, j ∈ l ∧ ∃ c, R j c
    · obtain ⟨j,hj,d,rd,hd⟩ := ih (fun j h => each j (.inr h)) tail
      by_cases head : ∃ c, R i c
      · obtain ⟨c,rc⟩ := head
        obtain ⟨e,re,he⟩ := each i (.inl rfl) c rc
        cases (le_total : d ≤ e ∨ e ≤ d) with
        | inl h =>
          refine ⟨j,.inr hj,d,rd,?_⟩
          rintro k (rfl|hk) f rf
          · exact le_trans h (he f rf)
          · exact hd k hk f rf
        | inr h =>
          refine ⟨i,.inl rfl,e,re,?_⟩
          rintro k (rfl|hk) f rf
          · exact he f rf
          · exact le_trans h (hd k hk f rf)
      · refine ⟨j,.inr hj,d,rd,?_⟩
        rintro k (rfl|hk) f rf
        · exact False.elim (head ⟨f,rf⟩)
        · exact hd k hk f rf
    · obtain ⟨j,hj,d,rd⟩ := some
      obtain ⟨c,rc,hc⟩ := each j hj d rd
      rcases hj with rfl|hj
      · refine ⟨j,.inl rfl,c,rc,?_⟩
        rintro k (rfl|hk) f rf
        · exact hc f rf
        · exact False.elim (tail ⟨k,hk,f,rf⟩)
      · exact False.elim (tail ⟨j,hj,d,rd⟩)

def rev {α : Sort _} (R : Fin n → Fin n → α) := fun a b => R b a
theorem Walk.flip (p : Walk G w s t a) : Walk (rev G) (rev w) t s a := by
  induction p with
  | nil => exact .nil
  | @step u v d _ e ih =>
    have r : Walk (rev G) (rev w) v u (0+w u v) := Walk.step .nil e
    rw [zero_add] at r
    rw [comm]
    exact r.append ih

theorem Best.flip (h : Best G w s t a) : Best (rev G) (rev w) t s a :=
  ⟨h.1.flip, fun _ p => h.2 p.flip⟩

/-- Truncate at the first visit to t, leaving no earlier edge entering t. -/
theorem truncate (pos : Positive G w) (ne : s ≠ t) (p : Walk G w s t a) :
    ∃ u d, Walk (fun x y => G x y ∧ y ≠ t) w s u d ∧ G u t ∧ d+w u t ≤ a := by
  suffices ∀ {v c}, Walk G w s v c →
      (v ≠ t ∧ Walk (fun x y => G x y ∧ y ≠ t) w s v c) ∨
      ∃ u d, Walk (fun x y => G x y ∧ y ≠ t) w s u d ∧ G u t ∧ d+w u t ≤ c from
    (this p).resolve_left (fun h => h.1 rfl)
  intro v c q
  induction q with
  | nil => exact .inl ⟨ne,.nil⟩
  | @step u v d _ e ih =>
    rcases ih with ⟨_,r⟩|⟨b,c,r,f,h⟩
    · by_cases hv : v = t
      · subst v; exact .inr ⟨_,_,r,e,le_refl _⟩
      · exact .inl ⟨hv,.step r ⟨e,hv⟩⟩
    · exact .inr ⟨_,_,r,f,le_trans h (grow (nonneg pos e))⟩

theorem shortest (pos : Positive G w) (p : Walk G w s t a) : ∃ b, Best G w s t b := by
  suffices ∀ (k : Nat) (l : List (Fin n)), l.length = k →
      ∀ {H : Rel n} {t c}, Positive H w → (∀ x y, H x y → y ∈ l) →
      Walk H w s t c → ∃ b, Best H w s t b from
    this n (List.finRange n) (by simp) pos (fun _ _ _ => List.mem_finRange _) p
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l len H t c hp hl q
    by_cases hst : s = t
    · subst t; exact ⟨0,.nil,fun _ r => r.ge hp⟩
    let J : Rel n := fun x y => H x y ∧ y ≠ t
    let R := fun u b => ∃ d, Walk J w s u d ∧ H u t ∧ b = d+w u t
    obtain ⟨u,d,r,e,_⟩ := truncate hp hst q
    have ht := hl _ _ e
    have step : ∀ i, i ∈ List.finRange n → ∀ c, R i c → ∃ d, R i d ∧ ∀ e, R i e → d ≤ e := by
      rintro i _ _ ⟨a,pa,ei,rfl⟩
      have hsize : (l.erase t).length < k := by
        have := List.length_erase_of_mem ht
        have := List.length_pos_of_mem ht
        omega
      obtain ⟨z,pz,mz⟩ := ih _ hsize _ rfl (H := J) (fun _ _ e => hp e.1)
        (fun x y e => (List.mem_erase_of_ne e.2).mpr (hl _ _ e.1)) pa
      refine ⟨_,⟨_,pz,ei,rfl⟩,?_⟩
      rintro _ ⟨_,pb,_,rfl⟩
      exact (shift _ _ _).mpr (mz pb)
    obtain ⟨i,_,_,⟨z,pz,ei,rfl⟩,mi⟩ := minimum (List.finRange n) R step
      ⟨u,List.mem_finRange _,_,d,r,e,rfl⟩
    refine ⟨_,.step (pz.mono (fun _ _ f => f.1)) ei,?_⟩
    intro b pb
    obtain ⟨j,d',r',e',h⟩ := truncate hp hst pb
    exact le_trans (mi j (List.mem_finRange _) _ ⟨d',r',e',rfl⟩) h

end SubsetFT
