import RestorableShortestPaths.CoreRelax

/-!
# Correctness of the layered search

At step k the frontier consists of exactly the vertices of hop distance k.
A canonical optimal path ending in the next frontier is offered, because
its prefix is the unique optimal path to its penultimate vertex. Thus the
minimum comparison in the batch recovers exactly the fixed route, even
when there are multiple hop-shortest paths.
-/

namespace RestorableShortestPaths.BFS

universe u
variable {V : Type u} {G : Graph V} {w : Arc V → Int} {π : Scheme V}
  {net : Network V} {s t x y : V} {st : State V} {n : Nat} {b : Entry V}

theorem zero_length (hg : Generated G w π) (hr : Reach G s t) (h : (π s t).length = 0) :
    s = t := by
  have hw := (hg.hit hr).shortest.walk
  rw [List.length_eq_zero_iff.mp h] at hw
  exact hw.nil_eq

theorem parent (hg : Generated G w π) (hr : Reach G s t) (h : (π s t).length = n + 1) :
    ∃ x, Reach G s x ∧ (π s x).length = n ∧ G.adj x t ∧ π s t = π s x ++ [(x,t)] := by
  have hne : π s t ≠ [] := fun he => by simp [he] at h
  obtain ⟨x,y,he⟩ : ∃ x y, π s t = (π s t).dropLast ++ [(x,y)] :=
    ⟨_,_,(List.dropLast_append_getLast hne).symm⟩
  have hopt := hg.hit hr
  rw [he] at hopt h
  obtain ⟨z,hz,ht⟩ := hopt.shortest.walk.split
  obtain ⟨rfl,ha,hw⟩ := ht.uncons
  have eq : π s z = (π s t).dropLast := (hg.hit hz.reach).eq (hopt.left hz ht)
  have hyt := hw.nil_eq
  subst y
  refine ⟨z,hz.reach,?_,ha,?_⟩
  · rw [eq]; simpa using h
  · rw [eq]; exact he

theorem mem_expand (hnet : Represents G w net) :
    (y,b) ∈ expand net st ↔ ∃ x ∈ st.frontier, ∃ e,
      st.table x = some e ∧ G.adj x y ∧ b = extend e x y (w (x,y)) := by
  rw [expand,List.mem_flatMap]
  refine exists_congr (fun x => and_congr_right fun _ => ?_)
  unfold arcs
  cases he : st.table x with
  | none => simp
  | some a =>
    constructor
    · intro hm
      obtain ⟨⟨z,d⟩,hz,eq⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨ha,rfl⟩ := (hnet _ _ _).mp hz
      exact ⟨a,rfl,ha,rfl⟩
    · rintro ⟨e,h,ha,rfl⟩
      cases h
      exact List.mem_map.mpr ⟨(_,w (x,y)),(hnet _ _ _).mpr ⟨ha,rfl⟩,rfl⟩

variable [DecidableEq V]

theorem initial_invariant (hg : Generated G w π) (s : V) :
    Invariant G w π s 0 (initial s) := by
  constructor
  · intro x e he
    by_cases hx : x = s
    · subst x
      simp only [initial,↓reduceIte,Option.some.injEq] at he
      exact ⟨[],.nil s,by simp,he.symm⟩
    · simp [initial,hx] at he
  · intro x hr h
    have hxs := zero_length hg hr (by omega)
    subst x
    simp [initial,hg.scheme.self,code]
  · intro x
    simp only [initial,List.mem_singleton]
    exact ⟨fun h => by subst x; exact ⟨(Walk.nil _).reach,by rw [hg.scheme.self];rfl⟩,
      fun h => (zero_length hg h.1 h.2).symm⟩
  · exact List.nodup_singleton _

theorem step_sound (hi : Invariant G w π s n st) (hnet : Represents G w net)
    (he : (step net st).table y = some b) :
    ∃ p, Walk G s y p ∧ p.length ≤ n + 1 ∧ b = code w p := by
  rcases load_from he with hold | hnew
  · obtain ⟨p,hp,hl,rfl⟩ := hi.sound hold
    exact ⟨_,hp,by omega,rfl⟩
  · obtain ⟨x,_,e,hxe,ha,rfl⟩ := (mem_expand hnet).mp hnew
    obtain ⟨p,hp,hl,rfl⟩ := hi.sound hxe
    exact ⟨_,hp.append (.single ha),by simpa using hl,extend_code _ _ _ _⟩

theorem step_reached (hg : Generated G w π) (hi : Invariant G w π s n st)
    (hnet : Represents G w net) (hr : Reach G s y) (hl : (π s y).length ≤ n + 1) :
    (step net st).table y = some (code w (π s y)) := by
  have hm : st.table y = some (code w (π s y)) ∨ (y,code w (π s y)) ∈ expand net st := by
    by_cases h : (π s y).length ≤ n
    · exact Or.inl (hi.reached hr h)
    obtain ⟨x,hx,he,ha,hh⟩ := parent hg hr (show (π s y).length = n + 1 by omega)
    refine Or.inr ((mem_expand hnet).mpr ⟨x,(hi.layer _).mpr ⟨hx,he⟩,
      _,hi.reached hx he.le,ha,?_⟩)
    rw [extend_code,hh]
  obtain ⟨b,hb,hb'⟩ := load_min hm
  obtain ⟨p,hp,_,rfl⟩ := step_sound hi hnet hb
  rwa [(hg.hit hr).unique p hp hb'] at hb

theorem step_invariant (hg : Generated G w π) (hi : Invariant G w π s n st)
    (hnet : Represents G w net) : Invariant G w π s (n+1) (step net st) := by
  refine ⟨fun h => step_sound hi hnet h,fun hr hl => step_reached hg hi hnet hr hl,?_,
    load_nodup _ _⟩
  intro x
  rw [step,load_frontier]
  constructor
  · rintro ⟨hold,hnew⟩
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hnew
    obtain ⟨p,hp,hl,_⟩ := step_sound hi hnet hb
    have hmin := (hg.hit hp.reach).shortest.min p hp
    have hn : ¬ (π s x).length ≤ n := fun h => by
      have := hi.reached hp.reach h
      rw [hold] at this
      contradiction
    exact ⟨hp.reach,by omega⟩
  · rintro ⟨hr,h⟩
    constructor
    · cases he : st.table x with
      | none => rfl
      | some b =>
        obtain ⟨p,hp,hl,_⟩ := hi.sound he
        have := (hg.hit hr).shortest.min p hp
        omega
    · exact Option.ne_none_iff_exists'.mpr ⟨_,step_reached hg hi hnet hr h.le⟩

theorem run_invariant (hg : Generated G w π) (hnet : Represents G w net)
    (s : V) (n : Nat) : Invariant G w π s n (run net s n) := by
  induction n with
  | zero => exact initial_invariant hg _
  | succ n ih => exact step_invariant hg ih hnet

theorem run_hit [Fintype V] (hg : Generated G w π) (hnet : Represents G w net)
    (hr : Reach G s t) :
    (run net s (Fintype.card V)).table t = some (code w (π s t)) := by
  have hl := List.Nodup.length_le_card (hg.hit hr).shortest.simple
  simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil] at hl
  exact (run_invariant hg hnet _ _).reached hr (by omega)

theorem run_miss (hg : Generated G w π) (hnet : Represents G w net)
    (hr : ¬ Reach G s t) (k : Nat) : (run net s k).table t = none := by
  cases he : (run net s k).table t with
  | none => rfl
  | some b =>
    obtain ⟨p,hp,_,_⟩ := (run_invariant hg hnet _ _).sound he
    exact (hr hp.reach).elim

end RestorableShortestPaths.BFS
