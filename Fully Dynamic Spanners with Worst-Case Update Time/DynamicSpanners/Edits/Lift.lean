import DynamicSpanners.Edits.Five

namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

omit [Fintype V] in
theorem edits_union (a b c d : Graph V) :
    edits (a ∪ b) (c ∪ d) ≤ edits a c + edits b d := union_delta ..

omit [Fintype V] in
theorem no_edits (a : Graph V) : edits a a = 0 := by simp [edits]

theorem lift_add (f : Graph V → Graph V) {W C : ℕ}
    (step : ∀ (g : Graph V) e, Degree (insert e g) W → edits (f g) (f (insert e g)) ≤ C)
    (g h : Graph V) (inc : g ⊆ h) (deg : Degree h W) :
    edits (f g) (f h) ≤ C*(h \ g).card := by
  generalize he : (h \ g).card = n
  induction n generalizing g with
  | zero =>
    have eq : h = g := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)) inc
    rw [eq,no_edits]; exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨e,a⟩ := card_pos.mp (show 0 < (h \ g).card by omega)
    obtain ⟨m,no⟩ := mem_sdiff.mp a
    have sub : insert e g ⊆ h := insert_subset m inc
    have small : Degree (insert e g) W := by
      intro u
      apply le_trans _ (deg u)
      exact card_le_card fun x k => mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp k).2⟩
    have cut : h \ insert e g = (h \ g).erase e := by
      ext x; simp only [mem_sdiff,mem_erase,mem_insert]; grind
    have tail := ih (insert e g) sub (by rw [cut,card_erase_of_mem a,he]; rfl)
    rw [Nat.mul_succ,Nat.add_comm]
    exact (edits_tri _ (f (insert e g)) _).trans (Nat.add_le_add (step g e small) tail)

theorem lift_edit (f : Graph V → Graph V) {W C : ℕ}
    (step : ∀ (g : Graph V) e, Degree (insert e g) W → edits (f g) (f (insert e g)) ≤ C)
    (g h : Graph V) (a : Degree g W) (b : Degree h W) :
    edits (f g) (f h) ≤ C*edits g h := by
  have l := lift_add f step (g ∩ h) g inter_subset_left a
  have r := lift_add f step (g ∩ h) h inter_subset_right b
  have x : g \ (g ∩ h) = g \ h := by ext; simp
  have y : h \ (g ∩ h) = h \ g := by ext; simp
  rw [x,edits_comm] at l
  rw [y] at r
  conv => rhs; unfold edits; rw [Nat.mul_add]
  exact (edits_tri _ (f (g ∩ h)) _).trans (Nat.add_le_add l r)

theorem bottom_lift (m : Mode) (d : ℕ) (S : Finset V) {W z : ℕ}
    (bound : m = .three ∨ S.card ≤ z) (g h : Graph V)
    (a : Degree g W) (b : Degree h W) :
    edits (bottom m d S g) (bottom m d S h) ≤ cost m W z * edits g h := by
  apply lift_edit _ _ g h a b
  rintro G ⟨u,v⟩ deg
  have t := emit_delta G S deg m bound
  obtain ⟨p,q⟩ := B_insert G d u v
  exact (edits_union ..).trans ((Nat.add_le_add_left (Nat.add_le_add q p) _).trans t)

def Slots (W : ℕ) (gs : List (Graph V)) := ∀ g ∈ gs, Degree g W

theorem packed_slots {s W : ℕ} {gs : List (Graph V)} (p : Packed s gs) (le : s ≤ W) :
    Slots W gs := by
  induction gs with
  | nil => intro g m; contradiction
  | cons g gs ih =>
    intro h m
    rcases List.mem_cons.mp m with rfl | k
    · exact fun x => (p.1 x).trans le
    · exact ih p.2.2 _ k

theorem change_emit (m : Mode) (S : Finset V) {W z : ℕ} (bound : m = .three ∨ S.card ≤ z)
    {gs hs : List (Graph V)} (c : Change gs hs) (a : Slots W hs) :
    edits (emitAll m S gs) (emitAll m S hs) ≤ cost m W z := by
  induction c with
  | head g gs e =>
    have step := emit_delta g S (u := e.1) (v := e.2) (a _ (List.mem_cons_self ..)) m bound
    have eq := edits_union (m.emit g S) (emitAll m S gs) (m.emit (insert e g) S) (emitAll m S gs)
    rw [no_edits,Nat.add_zero] at eq
    exact eq.trans ((Nat.le_add_right ..).trans step)
  | @tail gs hs g _ ih =>
    have eq := edits_union (m.emit g S) (emitAll m S gs) (m.emit g S) (emitAll m S hs)
    rw [no_edits,Nat.zero_add] at eq
    exact eq.trans (ih fun x k => a x (List.mem_cons_of_mem g k))


theorem put_local (e : V × V) {s W : ℕ} (le : s ≤ W) {gs : List (Graph V)} (h : Slots W gs) :
    Slots W (put s e gs) ∧ (put s e gs = gs ∨ Change gs (put s e gs)) := by
  induction gs with
  | nil => exact ⟨h,.inl rfl⟩
  | cons g gs ih =>
    have head := h g (List.mem_cons_self ..)
    have tail : Slots W gs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [put]
    split
    next yes =>
      refine ⟨?_,.inr (.head ..)⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | k
      · exact out_add head (yes.trans_le le)
      · exact tail x k
    next =>
      obtain ⟨p,c⟩ := ih tail
      refine ⟨?_,c.imp (fun k => by rw [k]) (.tail g)⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | k
      · exact head
      · exact p x k

theorem drop_local (e : V × V) {W : ℕ} {gs : List (Graph V)} (h : Slots W gs) :
    Slots W (dropArc e gs) ∧ (dropArc e gs = gs ∨ Change (dropArc e gs) gs) := by
  induction gs with
  | nil => exact ⟨h,.inl rfl⟩
  | cons g gs ih =>
    have head := h g (List.mem_cons_self ..)
    have tail : Slots W gs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [dropArc]
    split
    next yes =>
      have c := Change.head (g.erase e) gs e
      rw [insert_erase yes] at c
      refine ⟨?_,.inr c⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | k
      · intro u
        apply le_trans _ (head u)
        exact card_le_card fun y a => mem_filter.mpr
          ⟨mem_univ _,(mem_erase.mp (mem_filter.mp a).2).2⟩
      · exact tail x k
    next =>
      obtain ⟨p,c⟩ := ih tail
      refine ⟨?_,c.imp (fun k => by rw [k]) (.tail g)⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | k
      · exact head
      · exact p x k

theorem lift_batch (m : Mode) (S : Finset V) {W z : ℕ} (bound : m = .three ∨ S.card ≤ z)
    (op : List (Graph V) → V × V → List (Graph V))
    (locality : ∀ gs e, Slots W gs → Slots W (op gs e) ∧
      (op gs e = gs ∨ Change gs (op gs e) ∨ Change (op gs e) gs))
    (es : List (V × V)) {gs : List (Graph V)} (a : Slots W gs) :
    Slots W (es.foldl op gs) ∧
    edits (emitAll m S gs) (emitAll m S (es.foldl op gs)) ≤ cost m W z * es.length := by
  induction es generalizing gs with
  | nil => exact ⟨a,(no_edits _).le.trans (Nat.zero_le _)⟩
  | cons e es ih =>
    obtain ⟨q,c⟩ := locality gs e a
    obtain ⟨r,b⟩ := ih q
    refine ⟨r,(edits_tri _ (emitAll m S (op gs e)) _).trans ?_⟩
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (cost m W z * es.length)]
    apply Nat.add_le_add _ b
    rcases c with eq | h | h
    · rw [eq,no_edits]; exact Nat.zero_le _
    · exact change_emit m S bound h q
    · rw [edits_comm]; exact change_emit m S bound h a

theorem group_lift (m : Mode) (S : Finset V) {s W z : ℕ} (le : s ≤ W)
    (bound : m = .three ∨ S.card ≤ z) (g : Graph V) {gs : List (Graph V)} (a : Slots W gs) :
    edits (emitAll m S gs) (emitAll m S (refresh s gs g)) ≤ cost m W z * edits (combine gs) g := by
  have rem (gs : List (Graph V)) (e : V × V) (h : Slots W gs) :
      Slots W (dropArc e gs) ∧ (dropArc e gs = gs ∨ Change gs (dropArc e gs) ∨ Change (dropArc e gs) gs) :=
    (drop_local e h).imp id (Or.imp id Or.inr)
  have add (gs : List (Graph V)) (e : V × V) (h : Slots W gs) :
      Slots W (put s e gs) ∧ (put s e gs = gs ∨ Change gs (put s e gs) ∨ Change (put s e gs) gs) :=
    (put_local e le h).imp id (Or.imp id Or.inl)
  obtain ⟨q,l⟩ := lift_batch m S bound (fun b x => dropArc x b) rem (combine gs \ g).toList a
  have r := (lift_batch m S bound (fun b x => put s x b) add (g \ combine gs).toList q).2
  rw [length_toList] at l r
  conv => rhs; unfold edits; rw [Nat.mul_add]
  exact (edits_tri _ _ _).trans (Nat.add_le_add l r)

end DynamicSpanners
