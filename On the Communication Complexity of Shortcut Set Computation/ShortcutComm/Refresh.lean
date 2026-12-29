import ShortcutComm.Delta

/-!
Lemmas 17 and 19. Alice recomputes the entire local table from a frozen
snapshot and sends the changes. Bob then does the same from the updated
snapshot. A final pair of empty lists terminates the loop.
-/

namespace ShortcutComm.Labels
open Protocol

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {A B : Graph V} {D : ℕ}
    {M N : Finset V} {s t u : Tables V} {up : Bool}

def first (M : Finset V) (D : ℕ) (t : Tables V) (A : Graph V) : Tables V :=
  (rule A M D (combined t), t.2)

def next (M : Finset V) (D : ℕ) (t : Tables V) (A B : Graph V) : Tables V :=
  let u := first M D t A
  (u.1, rule B M D (combined u))

def edits (s t : Tables V) := (changes s.1 t.1).card + (changes s.2 t.2).card

def weight (s : Tables V) := mass s.1 + mass s.2

def room (up : Bool) (D : ℕ) (t : Tables V) : ℕ :=
  if up then 2 * (Fintype.card V * D) - weight t else weight t

theorem rule_bounded (G : Graph V) (M : Finset V) (D : ℕ) (l : Lab V) :
    Bounded D (rule G M D l) := fun _ => Nat.min_le_left _ _

omit [Fintype V] [DecidableEq V] in
theorem combined_mono (h : s ≤ t) : combined s ≤ combined t :=
  fun x => max_le_max (h.1 x) (h.2 x)

def emit (M : Finset V) (D : ℕ) (s : Lab V) (t : Tables V) :
    Protocol (Graph V) (Graph V) (Lab V) :=
  (sendChanges D s).localize (fun G => rule G M D (combined t)) id

theorem emit_spec (A B : Graph V) (M : Finset V) (D : ℕ) (s : Lab V) (t : Tables V) :
    (emit M D s t).out A B = rule A M D (combined t) ∧
    (emit M D s t).cost A B ≤
      ((changes s (rule A M D (combined t))).card + 1) * wordBits V D := by
  simp only [emit, out_localize, cost_localize, id_eq]
  exact sendChanges_spec _ _ _ (rule_bounded _ _ _ _)

def round (M : Finset V) (D : ℕ) (t : Tables V) :
    Protocol (Graph V) (Graph V) (Tables V) :=
  (emit M D t.1 t).bind fun a =>
    (emit M D t.2 (a,t.2)).swap.map fun b => (a,b)

theorem round_spec (A B : Graph V) (M : Finset V) (D : ℕ) (t : Tables V) :
    (round M D t).out A B = next M D t A B ∧
    (round M D t).cost A B ≤ (edits t (next M D t A B) + 2) * wordBits V D := by
  obtain ⟨oa,ca⟩ := emit_spec A B M D t.1 t
  obtain ⟨ob,cb⟩ := emit_spec B A M D t.2 (first M D t A)
  simp only [round, out_bind, out_map, out_swap, cost_bind, cost_map, cost_swap, oa]
  constructor
  · exact congrArg (Prod.mk _) ob
  · apply le_trans (Nat.add_le_add ca cb)
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    unfold edits next first
    dsimp only
    omega

theorem stable_of_next (h : next M D t A B = t) : Stable A B M D t := by
  have ha : rule A M D (combined t) = t.1 := congrArg Prod.fst h
  have hb : rule B M D (combined (first M D t A)) = t.2 := congrArg Prod.snd h
  have hu : first M D t A = t := by rw [first,ha]
  rw [hu] at hb
  exact ⟨ha.symm,hb.symm⟩

omit [DecidableEq V] in
theorem edits_pos (h : s ≠ t) : 0 < edits s t := by
  unfold edits
  by_cases h1 : s.1 = t.1
  · have h2 : s.2 ≠ t.2 := fun h2 => h (Prod.ext h1 h2)
    have := changes_pos h2
    omega
  · have := changes_pos h1
    omega

omit [DecidableEq V] in
theorem weight_edits (h : s ≤ t) : edits s t + weight s ≤ weight t := by
  have ha := mass_changes h.1
  have hb := mass_changes h.2
  unfold edits weight
  omega

omit [DecidableEq V] in
theorem edits_comm (s t : Tables V) : edits s t = edits t s := by
  unfold edits
  rw [changes_comm s.1, changes_comm s.2]

/-- During initialization both tables rise. After marking both fall.
The latter inequality justifies taking the minimum with the old label
in §4.3.3. A marked sink recomputes to zero. -/
structure Ready (up : Bool) (A B : Graph V) (M : Finset V) (D : ℕ) (t : Tables V) : Prop where
  left : Bounded D t.1
  right : Bounded D t.2
  direction : if up then
    t.1 ≤ rule A M D (combined t) ∧ t.2 ≤ rule B M D (combined t)
  else
    rule A M D (combined t) ≤ t.1 ∧ rule B M D (combined t) ≤ t.2

theorem Ready.weight_le (h : Ready up A B M D t) :
    weight t ≤ 2 * (Fintype.card V * D) := by
  rw [weight,Nat.two_mul]
  exact Nat.add_le_add (mass_le h.left) (mass_le h.right)

theorem Ready.room_le (h : Ready up A B M D t) :
    room up D t ≤ 2 * (Fintype.card V * D) := by
  unfold room
  split
  · exact Nat.sub_le _ _
  · exact h.weight_le

theorem Ready.advance (h : Ready up A B M D t) :
    Ready up A B M D (next M D t A B) ∧
    edits t (next M D t A B) + room up D (next M D t A B) ≤ room up D t := by
  have hw := h.direction
  have hm (G : Graph V) {a b : Tables V} (he : a ≤ b) :
      rule G M D (combined a) ≤ rule G M D (combined b) :=
    rule_mono G (combined_mono he) (Finset.Subset.refl _)
  let u := first M D t A
  let v := next M D t A B
  have hleft : Bounded D v.1 := rule_bounded A M D (combined t)
  have hright : Bounded D v.2 := rule_bounded B M D (combined u)
  cases up with
  | true =>
    simp only [↓reduceIte] at hw
    have htu : t ≤ u := ⟨hw.1, le_rfl⟩
    have huv : u ≤ v := ⟨le_rfl, le_trans hw.2 (hm B htu)⟩
    have htv := le_trans htu huv
    have hr : Ready true A B M D v := by
      refine ⟨hleft,hright,?_⟩
      simp only [↓reduceIte]
      exact ⟨hm A htv, hm B huv⟩
    refine ⟨hr, ?_⟩
    change edits t v + room true D v ≤ room true D t
    simp only [room, ↓reduceIte]
    have := hr.weight_le
    have := weight_edits htv
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    have hut : u ≤ t := ⟨hw.1, le_rfl⟩
    have hvu : v ≤ u := ⟨le_rfl, le_trans (hm B hut) hw.2⟩
    have hvt := le_trans hvu hut
    refine ⟨⟨hleft,hright,?_⟩, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm A hvt, hm B hvu⟩
    · change edits t v + weight v ≤ weight t
      rw [edits_comm]
      exact weight_edits hvt


open Classical in
def loop (M : Finset V) (D : ℕ) :
    ℕ → Tables V → Protocol (Graph V) (Graph V) (Tables V)
  | 0, t => done t
  | fuel+1, t => (round M D t).bind fun u =>
    if u = t then done t else loop M D fuel u

theorem loop_spec (h : Ready up A B M D t) (fuel : ℕ) (hf : room up D t < fuel) :
    Stable A B M D ((loop M D fuel t).out A B) ∧
    room up D ((loop M D fuel t).out A B) ≤ room up D t ∧
    (loop M D fuel t).cost A B +
      3 * room up D ((loop M D fuel t).out A B) * wordBits V D ≤
        (3 * room up D t + 2) * wordBits V D := by
  classical
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨hr, hc⟩ := round_spec A B M D t
    obtain ⟨hnext,hdec⟩ := h.advance
    rw [loop, out_bind, cost_bind, hr]
    by_cases he : next M D t A B = t
    · simp only [he, ↓reduceIte, out_done, cost_done,Nat.add_zero]
      refine ⟨stable_of_next he,le_rfl,?_⟩
      have hzero : edits t (next M D t A B) = 0 := by rw [he] at hdec ⊢; omega
      rw [hzero, Nat.zero_add] at hc
      rw [Nat.add_mul, Nat.add_comm]
      exact Nat.add_le_add_left hc _
    · simp only [he, ↓reduceIte]
      have hp := edits_pos (Ne.symm he)
      obtain ⟨hs,hm,hb⟩ := ih hnext (by omega)
      refine ⟨hs, le_trans hm (by omega), ?_⟩
      rw [Nat.add_assoc]
      apply le_trans (Nat.add_le_add hc hb)
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      omega

def refresh (M : Finset V) (D : ℕ) (t : Tables V) :=
  loop M D (2 * (Fintype.card V * D) + 1) t

theorem refresh_spec (h : Ready up A B M D t) :
    Stable A B M D ((refresh M D t).out A B) ∧
    room up D ((refresh M D t).out A B) ≤ room up D t ∧
    (refresh M D t).cost A B +
      3 * room up D ((refresh M D t).out A B) * wordBits V D ≤
        (3 * room up D t + 2) * wordBits V D :=
  loop_spec h _ (Nat.lt_succ_of_le h.room_le)

def ones (V : Type) : Tables V := (fun _ => 1, fun _ => 1)

theorem ready_initial (A B : Graph V) (hd : 1 ≤ D) : Ready true A B ∅ D (ones V) := by
  have h (G : Graph V) : (fun _ : V => 1) ≤ rule G ∅ D (combined (ones V)) := by
    intro x
    refine Nat.le_min.mpr ⟨hd, ?_⟩
    simp [point]
  refine ⟨fun _ => hd,fun _ => hd,?_⟩
  simp only [↓reduceIte]
  exact ⟨h A,h B⟩

/-- Lemma 17. -/
def init (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) :=
  refresh ∅ D (ones V)

theorem init_spec (A B : Graph V) (hd : 1 ≤ D) :
    Stable A B ∅ D ((init V D).out A B) ∧
    (init V D).cost A B ≤ (6 * (Fintype.card V * D) + 2) * wordBits V D := by
  have h := ready_initial A B hd
  obtain ⟨hs, _, hc⟩ := refresh_spec h
  refine ⟨hs, le_trans (Nat.le_add_right _ _) (le_trans hc ?_)⟩
  apply Nat.mul_le_mul_right
  have := h.room_le
  omega

theorem Stable.bounded (h : Stable A B M D t) : Bounded D t.1 ∧ Bounded D t.2 := by
  constructor
  · rw [h.1]
    exact rule_bounded _ _ _ _
  · rw [h.2]
    exact rule_bounded _ _ _ _

theorem Stable.weight_le (h : Stable A B M D t) :
    weight t ≤ 2 * (Fintype.card V * D) := by
  rw [weight,Nat.two_mul]
  exact Nat.add_le_add (mass_le h.bounded.1) (mass_le h.bounded.2)

theorem Stable.ready_mark (h : Stable A B M D t) (hm : M ⊆ N) :
    Ready false A B N D t := by
  refine ⟨h.bounded.1,h.bounded.2,?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨le_trans (rule_mono A le_rfl hm) (le_of_eq h.1.symm),
    le_trans (rule_mono B le_rfl hm) (le_of_eq h.2.symm)⟩

/-- Lemma 19, a telescoping inequality. The last two empty messages
cost two words per nontrivial marking batch. A batch already marked
can be skipped by both parties from their shared state. -/
theorem mark_spec (h : Stable A B M D t) (hm : M ⊆ N) :
    Stable A B N D ((refresh N D t).out A B) ∧
    weight ((refresh N D t).out A B) ≤ weight t ∧
    (refresh N D t).cost A B +
      3 * weight ((refresh N D t).out A B) * wordBits V D ≤
        (3 * weight t + 2) * wordBits V D :=
  refresh_spec (h.ready_mark hm)

end
end ShortcutComm.Labels
