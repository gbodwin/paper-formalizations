import Restoration.Attainment
import Mathlib.Data.Fintype.Card

/-! A finite register machine for a distance query in Lemma 25.
One label per vertex, initialized at the target, with none for infinity.
An instruction reads two old labels, tests a deletion bit, and relaxes
both orientations of one edge. No recursion through predecessor labels
is charged as a register read. The state transitions are sequential. -/

namespace Restoration.Relax
open Finset
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E} {F : Finset E}
  {x y z : V} {e : E} {a d : ℝ}

abbrev Row (V : Type) := V → Option ℝ

def hit (r : Option ℝ) (d : ℝ) := ∃ a, r = some a ∧ a ≤ d

theorem hit.mono {r : Option ℝ} (h : hit r a) (le : a ≤ d) : hit r d := by
  obtain ⟨b,eq,l⟩ := h
  exact ⟨b,eq,l.trans le⟩

def sound (G : Graph V E) (F : Finset E) (y : V) (r : Row V) :=
  ∀ ⦃x d⦄, r x = some d → ∃ S, Walk G x y d S ∧ Disjoint S F

def better (w : ℝ) (old next : Option ℝ) :=
  match next with
  | none => old
  | some t =>
    match old with
    | none => some (w+t)
    | some a => some (min a (w+t))

theorem retain {u v : Option ℝ} (w : ℝ) (h : hit u d) : hit (better w u v) d := by
  obtain ⟨a,rfl,le⟩ := h
  cases v with
  | none => exact ⟨_,rfl,le⟩
  | some t => exact ⟨_,rfl,(min_le_left _ _).trans le⟩

theorem extend {u v : Option ℝ} (w : ℝ) (h : hit v d) : hit (better w u v) (w+d) := by
  obtain ⟨a,rfl,le⟩ := h
  cases u with
  | none => exact ⟨_,rfl,add_le_add le_rfl le⟩
  | some t => exact ⟨_,rfl,(min_le_right _ _).trans (add_le_add le_rfl le)⟩

variable {r : Row V}

theorem better_sound (h : sound G F y r) (ok : e ∉ F) (s : Step G e x z)
    (eq : better (G.w e) (r x) (r z) = some d) :
    ∃ S, Walk G x y d S ∧ Disjoint S F := by
  cases hz : r z with
  | none =>
    rw [hz] at eq
    exact h eq
  | some t =>
    obtain ⟨S,w,f⟩ := h hz
    have new : ∃ S, Walk G x y (G.w e+t) S ∧ Disjoint S F :=
      ⟨_,.cons s w,disjoint_insert_left.mpr ⟨ok,f⟩⟩
    rw [hz] at eq
    cases hx : r x with
    | none => rw [hx] at eq; cases eq; exact new
    | some b =>
      rw [hx] at eq
      change some (min b (G.w e+t)) = some d at eq
      rcases le_total b (G.w e+t) with le | le
      · rw [min_eq_left le] at eq; cases eq; exact h hx
      · rw [min_eq_right le] at eq; cases eq; exact new

variable [DecidableEq V]

def step (G : Graph V E) (F : Finset E) (e : E) (r : Row V) : Row V := fun x =>
  if e ∈ F then r x
  else if x = G.src e then better (G.w e) (r x) (r (G.dst e))
  else if x = G.dst e then better (G.w e) (r x) (r (G.src e))
  else r x

theorem step_sound (e : E) (h : sound G F y r) : sound G F y (step G F e r) := by
  intro x d eq
  unfold step at eq
  split at eq
  · exact h eq
  next ok =>
    split at eq
    · next hx => exact better_sound h ok (.inl ⟨hx,rfl⟩) eq
    split at eq
    · next hx => exact better_sound h ok (.inr ⟨hx,rfl⟩) eq
    exact h eq

theorem step_keep (G : Graph V E) (F : Finset E) (e : E) (h : hit (r x) d) :
    hit (step G F e r x) d := by
  unfold step
  split
  · exact h
  split
  · exact retain _ h
  split
  · exact retain _ h
  exact h

theorem step_take (s : Step G e x z) (ok : e ∉ F) (h : hit (r z) d) :
    hit (step G F e r x) (G.w e+d) := by
  rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [step, ite_eq_right ok, ite_eq_left rfl]
    exact extend _ h
  · rw [step, ite_eq_right ok]
    split
    · next he => rw [he]; exact extend _ h
    · rw [ite_eq_left rfl]; exact extend _ h

/-- A sweep of the input edge list. Count all instructions including skipped edges. -/
def sweep (G : Graph V E) (F : Finset E) : List E → Row V → Row V × ℕ
  | [], r => (r,0)
  | e::es, r =>
    let out := sweep G F es (step G F e r)
    (out.1,out.2+1)

theorem sweep_spec (L : List E) (h : sound G F y r) :
    sound G F y (sweep G F L r).1 ∧ (sweep G F L r).2 = L.length ∧
    (∀ x d, hit (r x) d → hit ((sweep G F L r).1 x) d) ∧
    ∀ e ∈ L, e ∉ F → ∀ x z d, Step G e x z → hit (r z) d →
      hit ((sweep G F L r).1 x) (G.w e+d) := by
  induction L generalizing r with
  | nil => exact ⟨h,rfl,fun _ _ p => p,by simp⟩
  | cons e L ih =>
    obtain ⟨ok,n,keep,takeE⟩ := ih (step_sound e h)
    refine ⟨ok,congrArg Nat.succ n,fun _ _ p => keep _ _ (step_keep G F e p),?_⟩
    intro b mem good x z d s t
    rcases List.mem_cons.mp mem with rfl | inL
    · exact keep _ _ (step_take s good t)
    exact takeE b inL good x z d s (step_keep G F e t)

def run (G : Graph V E) (F : Finset E) (L : List E) (y : V) : ℕ → Row V × ℕ
  | 0 => ((fun x => if x = y then some 0 else none),0)
  | n+1 =>
    let prev := run G F L y n
    let out := sweep G F L prev.1
    (out.1,prev.2+out.2)

theorem run_spec (G : Graph V E) (F : Finset E) (L : List E) (y : V) (n : ℕ) :
    sound G F y (run G F L y n).1 ∧ (run G F L y n).2 = n * L.length ∧
      hit ((run G F L y n).1 y) 0 := by
  induction n with
  | zero =>
    rw [run,Nat.zero_mul]
    refine ⟨?_,rfl,0,by simp,le_rfl⟩
    intro x d h
    change (if x = y then some (0 : ℝ) else none) = some d at h
    split at h
    · next eq => subst x; cases h; exact ⟨∅,.nil _,by simp⟩
    · contradiction
  | succ n ih =>
    obtain ⟨ok,len,keep,_⟩ := sweep_spec L ih.1
    rw [run]
    exact ⟨ok,by dsimp only; rw [len,ih.2.1,Nat.succ_mul],keep _ _ ih.2.2⟩

theorem cover {S : Finset E} {L : List E} (all : ∀ e, e ∈ L)
    (t : Trail G x y d S) (free : Disjoint S F) (n : ℕ) (size : S.card ≤ n) :
    hit ((run G F L y n).1 x) d := by
  induction t generalizing n with
  | nil => exact (run_spec G F L _ n).2.2
  | @cons e x z y a T s _ fresh ih =>
    rw [card_insert_of_notMem fresh] at size
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ok,f⟩ := disjoint_insert_left.mp free
      have h := ih f n (Nat.le_of_succ_le_succ size)
      exact (sweep_spec L (run_spec G F L y n).1).2.2.2 e (all e) ok x z a s h

variable [Fintype E]

/-- One query takes |E| sweeps. Trim guarantees a trail of at most |E| edges,
even for zero weights, multigraphs and unreachable vertex pairs. -/
def table (G : Graph V E) (F : Finset E) : Distances G F where
  query x y := (run G F univ.toList y (Fintype.card E)).1 x
  attained := fun {_ y _} h => (run_spec G F univ.toList y (Fintype.card E)).1 h
  best := by
    intro x y d S w free
    obtain ⟨a,T,t,sub,le⟩ := w.trim
    exact (cover (L := univ.toList) (by simp) t (Disjoint.mono_left sub free)
      (Fintype.card E) (card_le_univ T)).mono le

theorem query_work (G : Graph V E) (F : Finset E) (x y : V) :
    let z := run G F univ.toList y (Fintype.card E)
    z.1 x = (table G F).query x y ∧ z.2 = Fintype.card E * Fintype.card E := by
  exact ⟨rfl,by simpa using (run_spec G F univ.toList y (Fintype.card E)).2.1⟩

end
end Restoration.Relax

