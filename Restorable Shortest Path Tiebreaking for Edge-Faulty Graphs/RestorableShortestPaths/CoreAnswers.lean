import RestorableShortestPaths.CoreOffers

/-!
# Compact single-pair replacement output

The table stores the original hop distance by default. For each reference
arc (u,v) it has a row keyed by u containing v and the exceptional answer,
which can itself be none. Two directed probes handle either orientation
of a failed undirected edge. This also reports the default for any edge
absent from the pair subgraph. We do not enumerate all original graph
edges separately for each source pair.
-/

namespace RestorableShortestPaths.Replacement

open Interval

universe u

variable {V : Type u} {G : Graph V} {s t x y : V} {A p q l r : Route V} {e : Arc V}
  {M N : V → Option Mark}

abbrev Rows (V : Type u) := V → Option (V × Option Nat)

structure Answer (V : Type u) where
  defaultDist : Option Nat
  rows : Rows V

def disconnected (V : Type u) : Answer V := ⟨none,fun _ => none⟩

variable [DecidableEq V]

def probe (rows : Rows V) (e : Arc V) : Option (Option Nat) :=
  match rows e.1 with
  | none => none
  | some (v,d) => if e.2 = v then some d else none

def Answer.ask (a : Answer V) (e : Arc V) : Option Nat :=
  match probe a.rows e with
  | some d => d
  | none => (probe a.rows e.swap).getD a.defaultDist

/-- Indexed stores in path order, one row per reference arc. -/
def fill (get : Nat → Option Nat) : Nat → Route V → Rows V
  | _, [] => fun _ => none
  | i, a :: p =>
    let d := get i
    let rest := fill get (i+1) p
    fun x => if x = a.1 then some (a.2,d) else rest x

theorem fill_at (get : Nat → Option Nat) (i : Nat) (hs : Simple t (l ++ e :: r)) :
    fill get i (l ++ e :: r) e.1 = some (e.2,get (i + l.length)) := by
  induction l generalizing i with
  | nil => simp [fill]
  | cons a l ih =>
    obtain ⟨hne,ht⟩ := simple_cons.mp hs
    have hh : e.1 ≠ a.1 := fun h => hne (h ▸ mem_source
      (List.mem_append_right l (List.mem_cons_self (a := e) (l := r))) t)
    rw [List.cons_append,fill]
    simp only [ite_eq_right hh,ih _ ht,List.length_cons]
    rw [show i + 1 + l.length = i + (l.length+1) by omega]

theorem probe_at (get : Nat → Option Nat) (hs : Simple t (l ++ e :: r)) :
    probe (fill get 0 (l ++ e :: r)) e = some (get l.length) := by
  rw [probe,fill_at get 0 hs,Nat.zero_add]
  simp

theorem probe_absent (get : Nat → Option Nat) (i : Nat) (he : e ∉ p) :
    probe (fill get i p) e = none := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    have hp : e ∉ p := fun h => he (List.mem_cons_of_mem _ h)
    by_cases hh : e.1 = a.1
    · have hne : e.2 ≠ a.2 := fun h => he (List.mem_cons.mpr (Or.inl (Prod.ext hh h)))
      simp [probe,fill,hh,hne]
    · simpa only [probe,fill,ite_eq_right hh] using ih (i+1) hp

def prepare (n : Nat) (p : Route V) (M N : V → Option Mark) (A : Route V) : Answer V :=
  let h := n.log2 + 1
  let tree := (build h (offers p.length M N A)).1
  ⟨some p.length,fill (lookup h 0 tree) 0 p⟩

theorem probe_correct [Fintype V] (hp : Shortest G s t p)
    (hM : Correct G (On t p) s M) (hN : Correct G (On t p) t N)
    (hA : ArcList G A) (he : e ∈ p) :
    probe (prepare (Fintype.card V) p M N A).rows e = some (distance (G.delete e) s t) := by
  obtain ⟨u,v⟩ := e
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp he
  unfold prepare
  rw [probe_at _ hp.simple]
  have hlen := List.Nodup.length_le_card hp.simple
  simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil] at hlen
  have hbound : Fintype.card V < 2 ^ ((Fintype.card V).log2+1) := Nat.lt_log2_self
  exact congrArg some (index_answer hp hM hN hA _ (by omega))

theorem prepare_correct [Fintype V] (hp : Shortest G s t p)
    (hM : Correct G (On t p) s M) (hN : Correct G (On t p) t N)
    (hA : ArcList G A) (e : Arc V) :
    (prepare (Fintype.card V) p M N A).ask e = distance (G.delete e) s t := by
  unfold Answer.ask
  by_cases h : e ∈ p
  · rw [probe_correct hp hM hN hA h]
  have hh : probe (prepare (Fintype.card V) p M N A).rows e = none := probe_absent _ _ h
  rw [hh]
  by_cases h' : e.swap ∈ p
  · rw [probe_correct hp hM hN hA h',Graph.delete_swap]
    rfl
  have hh' : probe (prepare (Fintype.card V) p M N A).rows e.swap = none := probe_absent _ _ h'
  rw [hh',(hp.delete ⟨h,h'⟩).distance]
  rfl

theorem disconnected_correct (hr : ¬ Reach G s t) (e : Arc V) :
    (disconnected V).ask e = distance (G.delete e) s t := by
  have h : ¬ Reach (G.delete e) s t := fun ⟨_,hw⟩ => hr hw.of_delete.1.reach
  rw [distance_unreachable h]
  rfl

/-- Node visits by one lookup. The address arithmetic uses the heights
0 through h. Their powers of two fit in one index word. -/
def visits : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k+1, a, i =>
    let mid := a + 2^k
    1 + if i < mid then visits k a i else visits k mid i

omit [DecidableEq V] in
theorem visits_eq (h a i : Nat) : visits h a i = h + 1 := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih => simp only [visits,ih,ite_self]; omega

def rowVisits (h : Nat) : Nat → Route V → Nat
  | _, [] => 0
  | i, _ :: p => visits h 0 i + 1 + rowVisits h (i+1) p

omit [DecidableEq V] in
theorem rowVisits_eq (h i : Nat) (p : Route V) :
    rowVisits h i p = p.length * (h + 2) := by
  induction p generalizing i with
  | nil => simp [rowVisits]
  | cons a p ih => rw [rowVisits,visits_eq,ih,List.length_cons,Nat.succ_mul]; omega

/-- One candidate pass, interval-tree node visits, and all exception-row
lookups and writes. Endpoint preprocessing is counted independently. -/
def prepareWork (n : Nat) (p : Route V) (M N : V → Option Mark) (A : Route V) : Nat :=
  let h := n.log2+1
  A.length + (build h (offers p.length M N A)).2 + rowVisits h 0 p

omit [DecidableEq V] in
theorem prepare_work (n : Nat) (p : Route V) (M N : V → Option Mark) (A : Route V) :
    prepareWork n p M N A ≤ A.length * (2 + 4 * (n.log2+1)) + p.length * (n.log2+3) := by
  unfold prepareWork
  simp only [rowVisits_eq]
  apply Nat.add_le_add_right
  have h := (build_work (n.log2+1) (offers p.length M N A)).trans
    (Nat.mul_le_mul_right _ (offers_length _ _ _ _))
  rw [Nat.mul_add A.length 2]
  rw [Nat.mul_add A.length 1,Nat.mul_one] at h
  omega

end RestorableShortestPaths.Replacement
