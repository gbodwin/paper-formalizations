import OnlineReachabilityPreservers.WindowStripTransfer

/-! Terminal colors. A terminal can be shared by two distant levels.
On moves avoiding one level, coincidence reduces to one shift at
the other level, even if the terminal equivalence uses many moves. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
variable {n limit d : ℕ} {i j : Fin n}
variable {x y z : Group n limit d}

def SameAway (j : Fin n) (s t : State n limit d) :=
  ∀ w : Test n limit, j ∉ w.val → s w = t w

private theorem tail_away {w : Test n limit} (off : j ∉ w.val) : j ∉ (rest w).val :=
  fun h => off (List.tail_subset _ h)

theorem SameAway.move_eq {s t : State n limit d} (e : SameAway j s t)
    (i : Fin n) (a : ZMod d) : SameAway j (move i a s) (move i a t) := by
  intro w off
  simp only [move,gate,e w off,e _ (tail_away off)]

theorem shift_hidden (s : State n limit d) (j : Fin n) (a : ZMod d) :
    SameAway j (move j a s) s := by
  intro w off
  have h : w.val.head? ≠ some j := by
    rcases w with ⟨_ | ⟨k,l⟩,h⟩ <;> simp_all
    grind
  simp [move,gate,h]

def Linked (i j : Fin n) (x y : Group n limit d) :=
  ∃ a : ZMod d, ∀ s, SameAway j (y s) (move i a (x s))

theorem Linked.refl (i j : Fin n) (x : Group n limit d) : Linked i j x x :=
  ⟨0,fun s w _ => by rw [idle]⟩

theorem Linked.trans (e : Linked i j x y) (f : Linked i j y z) : Linked i j x z := by
  obtain ⟨a,u⟩ := e
  obtain ⟨b,v⟩ := f
  refine ⟨b+a,fun s w off => ?_⟩
  rw [v s w off, (u s).move_eq i b w off,successive]

theorem Linked.symm (e : Linked i j x y) : Linked i j y x := by
  obtain ⟨a,u⟩ := e
  refine ⟨-a,fun s w off => ?_⟩
  rw [(u s).move_eq i (-a) w off,successive,neg_add_cancel,idle]

def terminal (i j : Fin n) (x : Group n limit d) :=
  { y | Linked i j x y ∧ Linked j i x y }

theorem terminal_eq : terminal i j x = terminal i j y ↔ Linked i j x y ∧ Linked j i x y := by
  constructor
  · intro eq
    change y ∈ terminal i j x
    rw [eq]
    exact ⟨.refl ..,.refl ..⟩
  rintro ⟨a,b⟩
  exact Set.ext fun z => ⟨fun h => ⟨a.symm.trans h.1,b.symm.trans h.2⟩,
    fun h => ⟨a.trans h.1,b.trans h.2⟩⟩

theorem terminal_low (i j : Fin n) (x : Group n limit d) (a : ZMod d) :
    terminal i j x = terminal i j (shift limit i a * x) := by
  refine terminal_eq.mpr ⟨⟨a,fun _ _ _ => rfl⟩,⟨0,fun s => ?_⟩⟩
  rw [idle]
  exact shift_hidden (x s) i a

theorem terminal_high (i j : Fin n) (x : Group n limit d) (a : ZMod d) :
    terminal i j x = terminal i j (shift limit j a * x) := by
  exact terminal_eq.mpr (terminal_eq.mp (terminal_low j i x a)).symm

theorem no_mark (w : Word n d) (off : ∀ a ∈ w, a.1 ≠ j)
    (u : Test n limit) (hit : j ∈ u.val) : read limit w seed u = 0 := by
  induction w generalizing u with
  | nil =>
    have ne : u.val ≠ [] := fun e => by simp [e] at hit
    simp [seed,ne]
  | cons a w ih =>
    have old := ih fun b h => off b (List.mem_cons_of_mem a h)
    rw [read_cons,Equiv.Perm.mul_apply,shift_apply]
    by_cases h : u.val.head? = some a.1
    · have keep : j ∈ (rest u).val := by
        have ne := (off a (by simp)).symm
        rcases u with ⟨_ | ⟨k,l⟩,h'⟩
        · simp at hit
        simp only [List.head?_cons,Option.some.injEq] at h
        subst k
        exact (List.mem_cons.mp hit).resolve_left ne
      simp [move,gate,old u hit,old _ keep]
    simp [move,gate,old u hit,h]

theorem hidden_identity [Nontrivial (ZMod d)] (w : Word n d)
    (short : w.length ≤ limit) (off : ∀ a ∈ w, a.1 ≠ j)
    (same : SameAway j (read limit w seed) seed) : read limit w = 1 := by
  apply (action limit).transfer_seed w short
  funext u
  by_cases hit : j ∈ u.val
  · have ne : u.val ≠ [] := fun e => by simp [e] at hit
    rw [no_mark w off u hit]
    simp [seed,ne]
  exact same _ hit

theorem Linked.localize [Nontrivial (ZMod d)] (e : Linked i j x y)
    (ne : i ≠ j) (w : Word n d) (short : w.length < limit)
    (off : ∀ a ∈ w, a.1 ≠ j) (path : read limit w * x = y) :
    ∃ a, shift limit i a * x = y := by
  obtain ⟨a,h⟩ := e
  have kill := (h (x.symm seed)).move_eq i (-a)
  rw [← path,Equiv.Perm.mul_apply,Equiv.apply_symm_apply,successive,neg_add_cancel,idle] at kill
  have eq := hidden_identity ((i,-a)::w) short (j := j) (by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|m
    · exact ne
    exact off b m) kill
  rw [read_cons] at eq
  have both := congrArg (fun g => shift limit i a * g) eq
  simp only [← mul_assoc,← shift_add,add_neg_cancel,shift_zero,one_mul,mul_one] at both
  exact ⟨a,both ▸ path⟩

end OnlineReachabilityPreservers.WindowStrip
