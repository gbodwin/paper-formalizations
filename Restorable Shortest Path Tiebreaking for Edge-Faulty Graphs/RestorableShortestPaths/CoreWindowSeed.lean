import RestorableShortestPaths.CoreWindowData

/-!
# Local initialization from surviving ports

An incoming port is suppressed exactly when its undirected edge failed.
For each remaining port and cut the vertex inspects the lower-fault
record sent by that neighbor. The best surviving extension is the seed.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H d f bits : Nat} {s t x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e : Arc (Fin n)}
  {J : Key (Fin n)} {c : Cut (Fin n)} {p F : Route (Fin n)}
  {D : Data n} {net : Inputs n} {r : Record n} {a : Label n} {v : Int}

def survive (F : Route (Fin n)) (net : Inputs n) : Inputs n :=
  fun x => (net x).filter (fun p => F.all (fun e => decide ((p.1,x) ≠ e ∧ (p.1,x) ≠ e.swap)))

theorem incoming_survive (h : Incoming G w net) (F : Route (Fin n)) :
    Incoming (G.without F) w (survive F net) := by
  intro x y v
  simp only [survive,List.mem_filter,h x y v,List.all_eq_true,decide_eq_true_eq,
    Graph.without_adj,SameEdge]
  grind

def extend (y : Fin n) (v : Int) (a : Label n) : Label n :=
  ⟨a.hops+1,a.weight+v,some y⟩

theorem extend_label :
    extend y (w (y,x)) (label w p) = label w (p ++ [(y,x)]) := by
  simp [extend,label]

def ask (D : Data n) (y : Fin n) (v : Int) (c : Cut (Fin n)) : Option (Label n) := do
  let r ← D y c.lower
  if locate r.val.hops c.edge r.trail = none then some (extend y v r.val) else none

def seeds (J : Key (Fin n)) (D : Data n) (ports : Ports n) : List (Label n) :=
  ports.flatMap fun p => J.cuts.filterMap (ask D p.1 p.2)

theorem ask_iff : ask D y v c = some a ↔
    ∃ r, D y c.lower = some r ∧ locate r.val.hops c.edge r.trail = none ∧
      a = extend y v r.val := by
  cases h : D y c.lower <;> simp [ask,h,eq_comm]

theorem seeds_iff {ports : Ports n} : a ∈ seeds J D ports ↔
    ∃ y v, (y,v) ∈ ports ∧ ∃ c ∈ J.cuts, ask D y v c = some a := by
  simp only [seeds,List.mem_flatMap,List.mem_filterMap,Prod.exists]

def seed (J : Key (Fin n)) (D : Data n) (net : Inputs n) (L B : Nat) (x : Fin n) :
    Option (Label n) :=
  if (offset J D L B x).isSome then best (seeds J D (survive J.full net x)) else none

def search (J : Key (Fin n)) (D : Data n) (net : Inputs n) (s : Fin n) (bits L B : Nat) :
    Search n bits :=
  ⟨s,survive J.full net,offset J D L B,seed J D net L B⟩

theorem Accurate.seeds_actual (h : Accurate J G ρ w s L B D)
    (hJ : J.Legal G f) (hr : RPTS G f ρ) (hn : Incoming G w net)
    (hx : offset J D L B x = some d) (ha : a ∈ seeds J D (survive J.full net x)) :
    Actual (G.without J.full) w {s} x s a := by
  obtain ⟨y,v,hy,c,hc,ha⟩ := seeds_iff.mp ha
  obtain ⟨he,rfl⟩ := (incoming_survive hn _ _ _ _).mp hy
  obtain ⟨r,hy,hf,rfl⟩ := ask_iff.mp ha
  have hav := h.neighbor_safe hJ hr hx hc he hy hf
  obtain ⟨hj,rfl⟩ := h.sound hc hy
  have hp := (hr _ (hJ.lower hc).1 (hJ.lower hc).2.1.le).hit hj
  have hw : Walk (G.without J.full) s y (ρ c.lower s y) := by
    rw [← (hJ c hc).2.2]
    exact hp.walk.delete hav
  exact ⟨Finset.mem_singleton_self _,_,hw.append (.single he),extend_label⟩

theorem Accurate.sound_search (h : Accurate J G ρ w s L B D)
    (hJ : J.Legal G f) (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hf : Fits (G.without J.full) w (ρ J.full) bits) :
    (search J D net s bits L B).Sound (G.without J.full) w (ρ J.full) := by
  refine ⟨hg _ hJ.valid hJ.length,incoming_survive hn _,hf,?_⟩
  intro x a ha
  change seed J D net L B x = some a at ha
  unfold seed at ha
  split at ha
  · rename_i hh
    obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp hh
    exact h.seeds_actual hJ hg.rpts hn hx (best_mem ha)
  · contradiction

theorem Accurate.exact_seed (h : Accurate J G ρ w s L B D)
    (hJ : J.Legal G f) (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hx : offset J D L B x = some d) (hy : J.Region G ρ s L B y)
    (hl : Link (G.without J.full) (ρ J.full) s y x)
    (hc : c ∈ J.cuts) (ha : Avoids (ρ c.lower s y) c.edge) :
    seed J D net L B x = some (label w (ρ J.full s x)) := by
  have he := h.complete hc hy
  have hf : locate (ρ c.lower s y).length c.edge (tail (stored L B) (ρ c.lower s y)) = none := by
    cases ht : locate (ρ c.lower s y).length c.edge (tail (stored L B) (ρ c.lower s y)) with
    | none => rfl
    | some d =>
      have hh := locate_some.mp (Option.isSome_iff_exists.mpr ⟨d,ht⟩)
      exact ((window_iff.mpr hh).touch ha).elim
  have hh := hJ c hc
  have ha' := hg.stable c.lower hh.1.tail hh.2.1 c.edge (hh.1 _ List.mem_cons_self) s y ha
  have hs : ρ c.lower s y = ρ J.full s y := by
    exact ha'.trans (congrFun (congrFun
      (hg.setIndexed _ _ hh.1 hh.2.1 hJ.valid hJ.length hh.2.2) s) y)
  rw [seed,ite_eq_left (show (offset J D L B x).isSome = true by rw [hx];rfl)]
  apply best_exact (hg _ hJ.valid hJ.length)
    (fun _ hm => h.seeds_actual hJ hg.rpts hn hx hm)
  refine seeds_iff.mpr ⟨y,w (y,x),(incoming_survive hn _ _ _ _).mpr ⟨hl.edge,rfl⟩,
    c,hc,ask_iff.mpr ⟨_,he,hf,?_⟩⟩
  change label w (ρ J.full s x) = extend y (w (y,x)) (label w (ρ c.lower s y))
  rw [hs,extend_label,hl.path]

end RestorableShortestPaths.Distributed.Truncated
