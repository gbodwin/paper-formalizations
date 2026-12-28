import RestorableShortestPaths.CoreNetwork

/-!
# Propagating marks over saved layers

For each reference path, a first scatter marks its vertices. In each
saved layer the parent lookups refer only to earlier layers. We gather
the new marks for the current layer before performing its writes. Thus
an implementation can use one mutable vertex-addressed mark array. No
array copy or new shortest-path search is needed for an individual pair.
-/

namespace RestorableShortestPaths.BFS

open Replacement

universe u v
variable {V : Type u} [DecidableEq V] {G H : Graph V} {w : Arc V → Int}
    {π : Scheme V} {s t x : V} {net : Network V} {T : V → Prop} {flag : V → Bool}

def scatter {A : Type v} (old : V → A) : List (V × A) → V → A
  | [] => old
  | (x,a)::r => Function.update (scatter old r) x a

theorem scatter_get {A : Type v} (old f : V → A) (l : List V) (x : V) :
    scatter old (l.map (fun y => (y,f y))) x = if x ∈ l then f x else old x := by
  induction l with
  | nil => simp [scatter]
  | cons y l ih =>
    by_cases hx : x = y
    · subst y; simp [scatter]
    · simp [scatter,hx,ih]

def flags (t : V) (p : Route V) : V → Bool :=
  scatter (fun _ => false) ((vertices t p).map (fun x => (x,true)))

theorem flags_correct (t : V) (p : Route V) (x : V) : flags t p x = true ↔ On t p x := by
  unfold flags On
  rw [scatter_get _ (fun _ => true)]
  simp

abbrev Marks (V : Type u) := V → Option Mark

def cell (flag : V → Bool) (table : Table V) (prev : Marks V) (x : V) : Option Mark :=
  match table x with
  | none => none
  | some e =>
    if flag x then some ⟨e.depth,e.depth⟩ else
      match e.back.head? with
      | none => none
      | some a => (prev a.1).map fun m => ⟨m.dist+1,m.pivot⟩

def propagate (flag : V → Bool) (table : Table V) : List (List V) → Marks V
  | [] => fun _ => none
  | l::ls =>
    let prev := propagate flag table ls
    let batch := l.map (fun x => (x,cell flag table prev x))
    scatter prev batch

theorem propagate_get (flag : V → Bool) (table : Table V) (l : List V) (ls : List (List V))
    (x : V) : propagate flag table (l::ls) x =
    if x ∈ l then cell flag table (propagate flag table ls) x else propagate flag table ls x := by
  rw [propagate,scatter_get]

def marks (flag : V → Bool) (r : History V) : Marks V :=
  propagate flag r.final.table r.levels

/-- The tree is chosen in G. All its paths also lie in the subgraph H
on which the replacement query will run. -/
structure Ready (G H : Graph V) (π : Scheme V) (s : V) : Prop where
  sub : Subgraph H G
  kept : ∀ {x}, Reach G s x → Walk H s x (π s x)

omit [DecidableEq V] in
theorem Ready.hit (h : Ready G H π s) (hg : Generated G w π) (hr : Reach G s x) :
    Shortest H s x (π s x) := by
  refine ⟨h.kept hr,fun q hq => ?_⟩
  exact (hg.hit hr).shortest.min _ (hq.mono h.sub)

structure Annotated (G H : Graph V) (π : Scheme V) (s : V) (T : V → Prop) (k : Nat)
    (M : Marks V) : Prop where
  complete : ∀ {x}, Reach G s x → (π s x).length ≤ k →
    ∃ m, M x = some m ∧ Anchored H T s x (π s x) m
  present : ∀ {x m}, M x = some m → Reach G s x ∧ (π s x).length ≤ k

variable {table : Table V} {M : Marks V} {k : Nat}

omit [DecidableEq V] in
theorem next_cell (hg : Generated G w π) (hh : Ready G H π s)
    (ht : ∀ x, flag x = true ↔ T x)
    (he : table x = some (code w (π s x)))
    (hi : Annotated G H π s T k M) (hr : Reach G s x) (hl : (π s x).length = k+1) :
    ∃ m, cell flag table M x = some m ∧ Anchored H T s x (π s x) m := by
  have hp := hh.hit hg hr
  by_cases h : T x
  · exact ⟨_,by simp [cell,he,(ht _).mpr h,code],Anchored.here hp h⟩
  have hflag : flag x ≠ true := fun he => h ((ht _).mp he)
  obtain ⟨y,hy,hlen,_,eq⟩ := parent hg hr hl
  obtain ⟨m,hm,ha⟩ := hi.complete hy hlen.le
  rw [eq] at he hp ⊢
  exact ⟨_,by simp [cell,he,hflag,code,hm],ha.next hp h⟩

theorem propagate_annotated (hg : Generated G w π) (hnet : Represents G w net)
    (hh : Ready G H π s) (ht : ∀ x, flag x = true ↔ T x) (hs : T s)
    (he : ∀ {x}, Reach G s x → table x = some (code w (π s x))) (k : Nat) :
    Annotated G H π s T k (propagate flag table (track net s k).levels) := by
  induction k with
  | zero =>
    change Annotated G H π s T 0 (propagate flag table [[s]])
    constructor
    · intro x hr h
      have hxs := zero_length hg hr (by omega)
      subst x
      refine ⟨_,?_,Anchored.here (hh.hit hg hr) hs⟩
      simp [propagate_get,cell,he hr,(ht _).mpr hs,code]
    · intro x m hm
      by_cases hx : x = s
      · subst x
        exact ⟨(Walk.nil s).reach,by simp [hg.scheme.self]⟩
      · rw [propagate_get,ite_eq_right (by simpa using hx)] at hm
        contradiction
  | succ k ih =>
    rw [track_levels]
    have hlevel := (run_invariant hg hnet s (k+1)).layer
    constructor
    · intro x hr hl
      rw [propagate_get]
      split
      · rename_i hm
        exact next_cell hg hh ht (he hr) ih hr ((hlevel x).mp hm).2
      · rename_i hm
        have hn : (π s x).length ≠ k+1 := fun h => hm ((hlevel _).mpr ⟨hr,h⟩)
        exact ih.complete hr (by omega)
    · intro x m hm
      rw [propagate_get] at hm
      split at hm
      · rename_i hx
        obtain ⟨hr,hl⟩ := (hlevel _).mp hx
        exact ⟨hr,hl.le⟩
      · obtain ⟨hr,hl⟩ := ih.present hm
        exact ⟨hr,by omega⟩

theorem marks_correct [Fintype V] (hg : Generated G w π) (hnet : Represents G w net)
    (hh : Ready G H π s) (ht : ∀ x, flag x = true ↔ T x) (hs : T s) :
    Correct H T s (marks flag (track net s (Fintype.card V))) := by
  have he : ∀ {x}, Reach G s x →
      (track net s (Fintype.card V)).final.table x = some (code w (π s x)) := by
    intro x hr
    rw [track_final,run_hit hg hnet hr]
  have hi := propagate_annotated hg hnet hh ht hs he (Fintype.card V)
  constructor
  · intro x hr
    have hG := hr.mono hh.sub
    have hl := List.Nodup.length_le_card (hg.hit hG).shortest.simple
    simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil] at hl
    obtain ⟨m,hm,_⟩ := hi.complete hG (by omega)
    exact ⟨_,hm⟩
  · intro x m hm
    obtain ⟨hr,hl⟩ := hi.present hm
    obtain ⟨b,hb,ha⟩ := hi.complete hr hl
    have hmb : m = b := Option.some.inj (hm.symm.trans hb)
    subst b
    exact ⟨_,ha⟩

end RestorableShortestPaths.BFS
