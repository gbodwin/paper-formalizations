import Subsets
namespace Steal.Compute
open DFS
open Steal.Order (present)
variable {I J : Type} [DecidableEq I] [DecidableEq J]
structure Position (I : Type) where
  own : List I
  opp : List I
  free : List I
  turn : Bool
def correct (s : Position I) :=
  s.free.Nodup ∧ ∀ i, i ∈ s.free ↔ Free (present s.own) (present s.opp) i
def load (s : Position I) := s.own.length + s.opp.length + s.free.length
def play (s : Position I) (i : I) : Position I :=
  if s.turn then ⟨i::s.own,s.opp,s.free.erase i,false⟩
  else ⟨s.own,i::s.opp,s.free.erase i,true⟩

omit [DecidableEq I] in
theorem added (i : I) (A : List I) : present (i::A) = put (present A) i := by
  funext j; simp [present,put]

theorem legal (s : Position I) (ok : correct s) (i : I) : correct (play s i) := by
  obtain ⟨nd,eq⟩ := ok
  unfold play
  split <;> refine ⟨nd.erase i,?_⟩ <;> intro j <;>
    simp only [nd.mem_erase_iff,eq,added,Free,put] <;> grind

theorem reduces (s : Position I) (i : I) (m : i ∈ s.free) :
    (play s i).free.length + 1 = s.free.length ∧ load (play s i) = load s := by
  have := List.length_pos_of_mem m
  unfold play load
  split <;> simp only [List.length_erase_of_mem m,List.length_cons] <;> omega

def mm (C D : Circuit I J) : Rules (Position I) I where
  stop s := if hit D s.opp then some false else if hit C s.own then some true
    else if s.free.isEmpty then some false else none
  moves := Position.free
  child := play
  want := Position.turn
  flip := false
  size s := load s + 4

theorem bounded (C D : Circuit I J) (n d : Nat) (s : Position I)
    (l : load s ≤ n) (e : s.free.length ≤ d) : Bounded (mm C D) (2*n+7) d s := by
  have p : s.free.length ≤ n := by unfold load at l; omega
  induction d generalizing s with
  | zero =>
    rw [Bounded]
    refine ⟨by simp only [mm]; omega,fun _ => ?_⟩
    simpa [mm] using e
  | succ d ih =>
    rw [Bounded]
    refine ⟨by simp only [mm]; omega,?_⟩
    intro _ i m
    have h := reduces s i m
    apply ih <;> simp only [mm] <;> omega

def forced (C D : Circuit I J) (s : Position I) :=
  Force C.wins D.wins s.turn (present s.own) (present s.opp)

omit [DecidableEq J] in
theorem unfoldGame (C D : Circuit I J) (s : Position I) (ok : correct s)
    (a : ¬ C.wins (present s.own)) (b : ¬ D.wins (present s.opp)) (ne : s.free ≠ []) :
    forced C D s ↔
    if s.turn then (∃ i ∈ s.free, forced C D (play s i))
    else (∀ i ∈ s.free, forced C D (play s i)) := by
  rcases s with ⟨A,B,L,t⟩
  have eq := ok.2
  cases t <;> simp only [forced,play,Bool.false_eq_true,↓reduceIte,added] at *
  · constructor
    · intro h
      cases h with
      | done w _ => contradiction
      | wait _ _ f => exact fun i m => f i ⟨((eq i).mp m).2,((eq i).mp m).1⟩
    · intro h
      have live : ∃ i, i ∈ L := by cases L with
        | nil => contradiction
        | cons x xs => exact ⟨x,by simp⟩
      obtain ⟨i,m⟩ := live
      have g := (eq i).mp m
      exact .wait b ⟨i,g.2,g.1⟩ (fun j f => h j ((eq j).mpr ⟨f.2,f.1⟩))
  · constructor
    · intro h
      cases h with
      | done w _ => contradiction
      | play _ f next => exact ⟨_,(eq _).mpr f,next⟩
    · rintro ⟨i,m,w⟩
      exact .play b ((eq i).mp m) w

theorem terminal (C D : Circuit I J) (s : Position I) (ok : correct s) (v : Bool)
    (e : (mm C D).stop s = some v) : v = true ↔ forced C D s := by
  simp only [mm,List.isEmpty_iff] at e
  unfold forced
  split at e
  · cases e; exact ⟨fun h => by contradiction,fun w => False.elim (w.clear ((hit_correct _ _).mp (by assumption)))⟩
  · split at e
    · cases e; exact ⟨fun _ => .done ((hit_correct _ _).mp (by assumption)) (fun p => (by assumption : ¬ hit D s.opp = true) ((hit_correct _ _).mpr p)),fun _ => rfl⟩
    · split at e
      · rename_i n m empty
        cases e
        refine ⟨fun h => by contradiction,?_⟩
        intro h
        rcases s with ⟨A,B,L,t⟩
        have eq := ok.2
        simp only at empty m eq
        subst L
        cases h with
        | done w _ => exact False.elim (m ((hit_correct _ _).mpr w))
        | play _ f _ => exact False.elim (List.not_mem_nil ((eq _).mpr f))
        | wait _ live _ =>
          obtain ⟨i,f⟩ := live
          exact False.elim (List.not_mem_nil ((eq i).mpr ⟨f.2,f.1⟩))
      · contradiction

theorem mm_correct (C D : Circuit I J) (d : Nat) (s : Position I) (ok : correct s)
    (le : s.free.length ≤ d) :
    (solve (mm C D) d s).1 = true ↔ forced C D s := by
  induction d generalizing s with
  | zero =>
    have h : s.free = [] := by simpa using le
    cases e : (mm C D).stop s with
    | some v => rw [solve,e]; exact terminal _ _ _ ok v e
    | none => simp [mm,h] at e; split at e <;> simp_all <;> split at e <;> contradiction
  | succ d ih =>
    rw [solve]
    cases e : (mm C D).stop s with
    | some v => exact terminal _ _ _ ok v e
    | none =>
      have pre : ¬ C.wins (present s.own) ∧ ¬ D.wins (present s.opp) ∧ s.free ≠ [] := by
        simp only [mm,List.isEmpty_iff] at e
        split at e <;> try contradiction
        split at e <;> try contradiction
        split at e <;> try contradiction
        rename_i d0 c0 n
        exact ⟨fun w => c0 ((hit_correct _ _).mpr w),fun w => d0 ((hit_correct _ _).mpr w),n⟩
      rw [unfoldGame _ _ s ok pre.1 pre.2.1 pre.2.2]
      let f := fun i => solve (mm C D) d (play s i)
      have h (i : I) (m : i ∈ s.free) : (f i).1 = true ↔ forced C D (play s i) :=
        ih _ (legal s ok i) (by have := reduces s i m; omega)
      have z := (scan_iff (mm C D) s f s.free).1
      change (scan (mm C D) s f s.free).1 = true ↔ _
      cases t : s.turn
      · have q : (scan (mm C D) s f s.free).1 = false ↔
            ∃ i ∈ s.free, (f i).1 = false := by simpa [mm,matchesChild,t] using z
        simp only [Bool.false_eq_true,↓reduceIte]
        constructor
        · intro win i m
          apply (h i m).mp
          cases c : (f i).1 with
          | true => rfl
          | false => exact False.elim (Bool.false_ne_true ((q.mpr ⟨i,m,c⟩).symm.trans win))
        · intro all
          cases u : (scan (mm C D) s f s.free).1 with
          | true => rfl
          | false =>
            obtain ⟨i,m,b⟩ := q.mp u
            exact b.symm.trans ((h i m).mpr (all i m))
      · have q : (scan (mm C D) s f s.free).1 = true ↔
            ∃ i ∈ s.free, (f i).1 = true := by simpa [mm,matchesChild,t] using z
        rw [q,ite_eq_left rfl]
        exact ⟨fun ⟨i,m,a⟩ => ⟨i,m,(h i m).mp a⟩,fun ⟨i,m,a⟩ => ⟨i,m,(h i m).mpr a⟩⟩
end Steal.Compute
