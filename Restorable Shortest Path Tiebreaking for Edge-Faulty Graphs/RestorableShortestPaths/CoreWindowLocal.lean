import RestorableShortestPaths.CoreWindowDelays

/-!
# Using recovered local delays in the physical program

The schedule at x reads only the recovered words for jobs active at x.
There is no communication of delays between unrelated branches. A sender
and receiver can disagree about the delays of their inactive jobs without
affecting any queues or local states.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n m q bits L B t d cap σ : Nat} {s x y : Fin n} {A : State n}
  {net : Inputs n} {S : Finset (Fin n)} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}
  {J : Jobs n bits m} {a : Shift m q} {localWords : Fin n → Shift m q}

def Offers (A : State n) (a : Shift (addresses₁ n) q) (x y s : Fin n) :=
  (A x s).map fun _ => privateWord a x y s

theorem ExactRows.offer_count (h : ExactRows G ρ w S A)
    (a : Shift (addresses₁ n) q) (x y : Fin n) :
    (present (Offers A a x y)).card ≤ S.card := by
  apply Finset.card_le_card
  intro s hs
  obtain ⟨_,ho⟩ := Option.isSome_iff_exists.mp (mem_present.mp hs)
  obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp ho
  exact h.source hb

theorem ExactRows.offer_at_parent (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (a : Shift (addresses₁ n) q) (hy : (basePlan (row A s)).parent x = some y)
    (hσ : S.card ≤ σ) :
    (batch σ (Offers A a y x)).lookup s = some (privateWord a y x s) := by
  obtain ⟨hs,_,hj⟩ := h.base_port hg hy
  have hh : A y s = some (label w (ρ [] s y)) := (h.base hs).ok y hj
  rw [batch_lookup ((h.offer_count _ _ _).trans hσ),Offers,hh]
  rfl

def recovered (A : State n) (a : Shift (addresses₁ n) q) (H : Nat)
    (fallback : Fin q) (x : Fin n) : Shift (addresses₁ n) q :=
  fun i => let z := (id₁ n).symm i
           (seek z.2 (inbox A a z.1 x H)).getD fallback

def LocalShifts (J : Jobs n bits m) (a : Shift m q) (localWords : Fin n → Shift m q) : Prop :=
  ∀ x i, i ∈ participants J x → localWords x i = a i

theorem ExactRows.recovered (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (a : Shift (addresses₁ n) q) (fallback : Fin q) :
    LocalShifts (singles A net bits L B) a (Truncated.recovered A a (width L B) fallback) := by
  intro x i hi
  obtain ⟨⟨s,e⟩,rfl⟩ := (id₁ n).surjective i
  simp [Truncated.recovered,h.local_delay hg a hi]

def localPhase (J : Jobs n bits m) (d cap t : Nat) (localWords : Fin n → Shift m q)
    (U : Memory n m) : Memory n m :=
  let senders := fun y => batch cap (transmit J d t (localWords y) U y)
  fun i x => if (J i).offset x = none then U i x
    else if On d t (localWords x) i then tick (J i) x (t-(localWords x i).val) (U i x)
      (fun y => (senders y).lookup i)
    else U i x

def localRun (J : Jobs n bits m) (d cap : Nat) (localWords : Fin n → Shift m q) :
    Nat → Memory n m
  | 0 => fun i => (J i).seed
  | t+1 => localPhase J d cap t localWords (localRun J d cap localWords t)

theorem LocalShifts.word (h : LocalShifts J a localWords) {i : Fin m}
    (hx : (J i).offset x ≠ none) : localWords x i = a i := by
  apply h
  rw [participants,mem_present]
  cases hh : (J i).offset x <;> simp_all

theorem LocalShifts.messages (h : LocalShifts J a localWords) (U : Memory n m)
    (x : Fin n) :
    transmit J d t (localWords x) U x = transmit J d t a U x := by
  funext i
  by_cases hx : (J i).offset x = none
  · simp [transmit,hx]
  · simp [transmit,hx,On,h.word hx]

theorem LocalShifts.phase (h : LocalShifts J a localWords) (U : Memory n m) :
    localPhase J d cap t localWords U = Truncated.phase J d cap t a U := by
  funext i x
  by_cases hx : (J i).offset x = none
  · simp [localPhase,Truncated.phase,hx]
  · simp only [localPhase,Truncated.phase,h.messages,On,h.word hx]

theorem LocalShifts.run (h : LocalShifts J a localWords) (t : Nat) :
    localRun J d cap localWords t = simulate J d cap a t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [localRun,simulate,ih,h.phase]

theorem ExactRows.run₁_local (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (a : Shift (addresses₁ n) q) (fallback : Fin q) :
    localRun (singles A net bits L B) (L+B) cap (Truncated.recovered A a (width L B) fallback)
      (L+B+q) = run₁ A net bits L B cap a := (h.recovered hg a fallback).run _

end RestorableShortestPaths.Distributed.Truncated
