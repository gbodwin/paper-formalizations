import RestorableShortestPaths.CoreWindowSeed

/-!
# The bounded search reports exactly the requested jobs

The search can run at vertices with inexact tentative distances. A
publication guard compares the tentative hop count to the base distance
and tests the narrow window using lower records. If it passes, the true
optimum satisfies both restrictions too. Thus every published answer is
canonical and no noncanonical last arcs inflate the output size.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H d f bits : Nat} {s t x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e : Arc (Fin n)}
  {J : Key (Fin n)} {c : Cut (Fin n)} {p F : Route (Fin n)}
  {D : Data n} {net : Inputs n} {base : Cell n} {a : Label n}

theorem Key.Region.prev (hx : J.Region G ρ s L B x)
    (hl : Link (G.without J.full) (ρ J.full) s y x) : J.Region G ρ s L B y := by
  obtain ⟨_,t,ht,q,hq,he⟩ := hx
  refine ⟨hl.reach,t,ht,[(y,x)] ++ q,(Walk.single hl.edge).append hq,?_⟩
  rw [he,hl.path,List.append_assoc]

theorem Accurate.covered (h : Accurate J G ρ w s L B D)
    (hJ : J.Legal G f) (hg : Generates G f w ρ) (hn : Incoming G w net) :
    (search J D net s bits L B).Covered (G.without J.full) w (ρ J.full)
      (J.Region G ρ s L B) (L+B) := by
  refine ⟨fun hx => hx.1,fun hx hd => h.time hJ hg.rpts hx hd,?_⟩
  intro x d hx hd
  change offset J D L B x = some d at hd
  have h₀ := hg _ hJ.valid hJ.length
  rcases link_or_root h₀ hx.1 with rfl | ⟨y,hl⟩
  · have ha := (h.near (by unfold stored;omega) (offset_active hd) J.first_mem).touch
    have hs := (hJ.chosen J.first_mem hg.rpts hx.1).eq_nil
    rw [hs] at ha
    exact (ha avoids_nil).elim
  have hy := hx.prev hl
  by_cases hh : ∀ c ∈ J.cuts, ¬ Avoids (ρ c.lower s y) c.edge
  · obtain ⟨d',hy'⟩ := h.region_active hJ hg.rpts hy hh
    have he := (h.depth hJ hg.rpts hd).unique (h.depth hJ hg.rpts hy')
    subst d'
    exact .inr ⟨y,hy,hy',hl⟩
  push Not at hh
  obtain ⟨c,hc,ha⟩ := hh
  exact .inl (h.exact_seed hJ hg hn hd hy hl hc ha)

theorem Accurate.result (h : Accurate J G ρ w s L B D)
    (hJ : J.Legal G f) (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hf : Fits (G.without J.full) w (ρ J.full) bits)
    (ht : J.Eligible G ρ s t L B) :
    (search J D net s bits L B).run (L+B) t = some (label w (ρ J.full s t)) := by
  obtain ⟨d,hd⟩ := h.region_active hJ hg.rpts ht.region (fun c hc => (ht.near c hc).touch)
  exact (h.covered hJ hg hn).exact (h.sound_search hJ hg hn hf) ht.region (d := d) hd

def BaseOK (G : Graph (Fin n)) (ρ : Family (Fin n)) (w : Arc (Fin n) → Int)
    (s : Fin n) (base : Cell n) : Prop :=
  ∀ x, Reach G s x → base x = some (label w (ρ [] s x))

def report (J : Key (Fin n)) (D : Data n) (net : Inputs n) (base : Cell n)
    (s : Fin n) (bits L B : Nat) (t : Fin n) : Option (Label n) := do
  let r ← base t
  let a ← (search J D net s bits L B).run (L+B) t
  if allNear J D t L ∧ a.hops ≤ r.hops+B then some a else none

theorem report_iff :
    report J D net base s bits L B t = some a ↔
      ∃ r, base t = some r ∧ (search J D net s bits L B).run (L+B) t = some a ∧
        allNear J D t L = true ∧ a.hops ≤ r.hops+B := by
  cases hr : base t <;> cases ha : (search J D net s bits L B).run (L+B) t <;>
    simp [report,hr,ha]
  grind

theorem Accurate.report_iff (h : Accurate J G ρ w s L B D)
    (hJ : J.Legal G f) (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hf : Fits (G.without J.full) w (ρ J.full) bits) (hb : BaseOK G ρ w s base) :
    report J D net base s bits L B t = some a ↔
      J.Eligible G ρ s t L B ∧ a = label w (ρ J.full s t) := by
  rw [Truncated.report_iff]
  have hL : L ≤ stored L B := by unfold stored width;omega
  constructor
  · rintro ⟨r,hr,ha,hh,hcap⟩
    obtain ⟨_,p,hp,hp'⟩ := (h.sound_search hJ hg hn hf).actual ha
    have hj : Reach (G.without J.full) s t := hp.reach
    obtain rfl := Option.some.inj (hr.symm.trans (hb t (hj.mono (G.without_sub _))))
    have hle := ((hg _ hJ.valid hJ.length).hit hj).shortest.min _ hp
    rw [hp'] at hcap
    have ht : J.Eligible G ρ s t L B :=
      ⟨hj,fun _ hc => h.near hL hh hc,hle.trans hcap⟩
    exact ⟨ht,Option.some.inj (ha.symm.trans (h.result hJ hg hn hf ht))⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨_,hb t (ht.joined.mono (G.without_sub _)),h.result hJ hg hn hf ht,
      h.of_region ht.region hL ht.near,ht.cap⟩

end RestorableShortestPaths.Distributed.Truncated
