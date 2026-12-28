import RestorableShortestPaths.CoreMarks

/-!
# Single-pair replacement algorithm

The pair computation takes two preprocessed trees, a target, and a list
of all directed arcs of a subgraph retaining the two trees. It performs
only RAM array visits, linked-list traversals and interval operations.
It also applies when the subgraph is the entire input graph.
-/

namespace RestorableShortestPaths.BFS

open Replacement

universe u
variable {V : Type u} [DecidableEq V] {G H : Graph V} {w : Arc V → Int}
    {π : Scheme V} {s t x : V} {net : Network V} {A E : Route V}

def solve (n : Nat) (t : V) (r q : History V) (A : Route V) : Answer V :=
  match r.final.table t with
  | none => disconnected V
  | some b =>
    let p := b.back.reverse
    let flag := flags t p
    prepare n p (marks flag r) (marks flag q) A

theorem solve_correct [Fintype V] (hg : Generated G w π) (hnet : Represents G w net)
    (hs : Ready G H π s) (ht : Ready G H π t) (hA : ArcList H A) (e : Arc V) :
    let n := Fintype.card V
    (solve n t (track net s n) (track net t n) A).ask e = distance (H.delete e) s t := by
  dsimp only
  by_cases hr : Reach G s t
  · have hp := hs.hit hg hr
    have hM := marks_correct hg hnet hs (flags_correct t (π s t)) hp.walk.start_mem
    have hN := marks_correct hg hnet ht (flags_correct t (π s t))
      (List.mem_append_right _ List.mem_cons_self)
    have he : (track net s (Fintype.card V)).final.table t = some (code w (π s t)) := by
      rw [track_final,run_hit hg hnet hr]
    simp only [solve,he,code,List.reverse_reverse]
    exact prepare_correct hp hM hN hA e
  · have h : ¬ Reach H s t := fun hr' => hr (hr'.mono hs.sub)
    have he : (track net s (Fintype.card V)).final.table t = none := by
      rw [track_final,run_miss hg hnet hr]
    simp only [solve,he]
    exact disconnected_correct h e

/-- Initialization, one visit per layer and two per vertex (gather and
scatter) in the mark propagation pass. -/
def markWork (n : Nat) (r : History V) : Nat :=
  n + r.levels.length + 2 * (r.levels.map List.length).sum

theorem mark_work [Fintype V] (hg : Generated G w π) (hnet : Represents G w net) (s : V) :
    let n := Fintype.card V
    markWork n (track net s n) ≤ 4*n+1 := by
  dsimp only
  have h := track_level_work hg hnet s (Fintype.card V)
  rw [markWork,track_length]
  omega

/-- The first probe checks reachability. The n answer and n flag cells
are initialized explicitly. The reference route is reversed, measured
and traversed for flagging. Powers of two can be prepared by doubling
once per height. The remaining work is the two mark passes and the
interval/exception computation. -/
def solveWork (n : Nat) (t : V) (r q : History V) (A : Route V) : Nat :=
  match r.final.table t with
  | none => n + 1
  | some b =>
    let p := b.back.reverse
    let flag := flags t p
    (1 + 2*n + 4*(p.length+1) + (n.log2+1)) + markWork n r + markWork n q +
      prepareWork n p (marks flag r) (marks flag q) A

def pairBound (n a : Nat) := 15*n + 8 + a*(2+4*(n.log2+1)) + n*(n.log2+3)

theorem solve_work [Fintype V] (hg : Generated G w π) (hnet : Represents G w net)
    (s t : V) (A : Route V) :
    let n := Fintype.card V
    solveWork n t (track net s n) (track net t n) A ≤ pairBound n A.length := by
  dsimp only
  have hs := mark_work hg hnet s
  have ht := mark_work hg hnet t
  dsimp only at hs ht
  have hlog := Nat.log2_le_self (Fintype.card V)
  unfold solveWork pairBound
  split
  · omega
  · rename_i b hb
    rw [track_final] at hb
    obtain ⟨p,hp,hl,rfl⟩ := (run_invariant hg hnet _ _).sound hb
    simp only [code,List.reverse_reverse]
    have h := prepare_work (Fintype.card V) p
      (marks (flags t p) (track net s (Fintype.card V)))
      (marks (flags t p) (track net t (Fintype.card V))) A
    have hle := Nat.mul_le_mul_right ((Fintype.card V).log2+3) hl
    omega

def both (E : Route V) : Route V := E ++ E.map Prod.swap

omit [DecidableEq V] in
theorem both_length (E : Route V) : (both E).length = 2 * E.length := by
  simp [both,two_mul]

omit [DecidableEq V] in
theorem both_mem (E : Route V) (a : Arc V) : a ∈ both E ↔ a ∈ E ∨ a.swap ∈ E := by
  rw [both,List.mem_append,List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb,rfl⟩; simpa
  · exact fun h => ⟨_,h,Prod.swap_swap _⟩

omit [DecidableEq V] in
theorem both_edges (h : Presentation G E) : ArcList G (both E) := by
  intro x y
  rw [both_mem]
  constructor
  · rintro (ha | ha)
    · exact h.valid _ ha
    · exact G.symm (h.valid _ ha)
  · intro ha
    obtain ⟨a,hm,he⟩ := h.cover ha
    rcases he with he | he
    · exact Or.inl (he.symm ▸ hm)
    · exact Or.inr (by rw [he,Prod.swap_swap];exact hm)

def single (n : Nat) (E : Route V) (s t : V) : Answer V :=
  let net := network E
  solve n t (track net s n) (track net t n) (both E)

theorem single_correct [Fintype V] (h : Presentation G E) (s t : V) (e : Arc V) :
    (single (Fintype.card V) E s t).ask e = distance (G.delete e) s t := by
  obtain ⟨ρ,_,hg,_⟩ := network_generated h
  have ready (x : V) : Ready G G (ρ []) x := ⟨fun ha => ha,fun hr => (hg.hit hr).shortest.walk⟩
  exact solve_correct hg (network_represents h) (ready s) (ready t) (both_edges h) e

end RestorableShortestPaths.BFS
