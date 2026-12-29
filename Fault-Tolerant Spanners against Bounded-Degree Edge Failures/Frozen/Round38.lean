prelude
import Transfer38

namespace Event38
open LocalGraph JointCover Fabric PairLaw Branch38

structure Answer (n : Nat) (U F : Type) where
  raw : Twin.Key (E n) → Nat
  rows : Twin.Key (E n) → Flow36.Table U (Twin.Edge F)

variable {U F : Type} [DecidableEq U] [DecidableEq F] {n W a T L c N j : Nat}
    {phys : F → U × U} {v : V n → U} {G : List F} {f : State n} {r : Answer n U F}

def Valid (phys : F → U × U) (v : V n → U) (G : List F) (L c N : Nat)
    (f : State n) (r : Answer n U F) : Prop :=
  let g : E n → U × U := Pad.via v id
  (∀ k : Twin.Key (E n), k.1 ∈ graph f →
    Twin.Directed phys G (Twin.endpoint g k).1 (Twin.endpoint g k).2 L (r.raw k) (r.rows k)) ∧
  Twin.Approx g phys (graph f) G (fun _ => 1) L c (100*(G.length*N*c)) r.raw r.rows

def tickets (phys : F → U × U) (v : V n → U) (G : List F) (L c : Nat)
    (f : State n) (r : Answer n U F) :=
  Appendix.samples (graph f) (fun _ => 1)
    (Twin.menu37 (Pad.via v id) phys (graph f) G (fun _ => 1) L c r.raw r.rows)

def fallback {X : Type} (d : X) (l : List X) := if l.length = 0 then [d] else l

theorem live {X : Type} (d : X) (l : List X) : 0 < (fallback d l).length := by
  unfold fallback
  split
  · exact Nat.succ_pos _
  · omega

def result (phys : F → U × U) (v : V n → U) (G : List F) (L c : Nat)
    (f : State n) (r : Answer n U F) :=
  fallback (f,[]) ((tickets phys v G L c f r).map fun b => (f,union G f (Appendix.project b)))

def Complete (phys : F → U × U) (v : V n → U) (G : List F) (W a T L c : Nat)
    (z : State n × List F) :=
  Ready W a T z.1 ∧ Quality phys v G z.2 W a T L (11*c/10)

/-- Feasibility for the particular simple terminal graph is enough. -/
def Feasible (phys : F → U × U) (v : V n → U) (G : List F) (W L c : Nat) :=
  ∀ f : State n, Fits f W → ∃ b, Mapped phys v G f L c b

omit [DecidableEq U] in
theorem byHost (host : LocalGraph.Host phys v G W L c) : Feasible phys v G W L c :=
  fun _ => WalkMix.embed host

theorem byShort {h : Nat} (inj : ∀ x y, v x = v y → x = y)
    (geo : ∀ x y, AtMost phys G h (v x,v y))
    (host : HostRouter phys (Pad.via v (@id (E n))) G h W L c) : Feasible phys v G W L c := by
  intro f fit
  apply host _ (simple f) (fun e _ => geo e.1 e.2)
  intro z
  by_cases hz : ∃ x, v x = z
  · obtain ⟨x,rfl⟩ := hz
    apply Nat.le_trans _ (fit x)
    apply mono
    intro e _
    unfold incident
    split
    next h =>
      have he : e.1 = x ∨ e.2 = x := h.imp (inj _ _) (inj _ _)
      simp [he]
    next => exact Nat.zero_le _
  · apply Nat.le_trans (m := mass (graph f) (fun _ => 0))
    · apply mono
      intro e _
      have ht : ∀ x, v x ≠ z := fun x hx => hz ⟨x,hx⟩
      simp [incident,Pad.via,ht]
    · simp [mconst]

theorem conditional (h : Ready W a T f) (ok : Valid phys v G L c N f r)
    (nd : G.Nodup) (mg : 0 < G.length) (hn : 0 < N)
    (inj : ∀ x y, v x = v y → x = y) (host : Feasible phys v G W L c)
    (hc : 0 < c) (hj : 400*j ≤ c) :
    risk (result phys v G L c f r) (Complete phys v G W a T L c) G.length (2^j) := by
  let g : E n → U × U := Pad.via v id
  obtain ⟨b,hb⟩ := host f h.high
  have off (e : E n) (h : e ∈ graph f) : (g e).1 ≠ (g e).2 := by
    intro he
    exact Nat.ne_of_lt (edge_order h).1 (congrArg Fin.val (inj _ _ he))
  have sz := Appendix.totalBound off hn hb
  have em : Embeds (fun z => g z.1) phys (Appendix.jobs (graph f) (fun _ => 1))
      G L c (fun z => b z.1) := by
    rw [Appendix.oneJob]
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact hb.1 x hx
    · intro e
      rw [List.flatMap_map]
      exact hb.2 e
  obtain ⟨hp,_,_,ht⟩ := Twin.lemma33 (simple f) (fun _ _ => by decide) hc hj
    (Nat.mul_pos (Nat.mul_pos mg hn) hc) sz ⟨_,em⟩ ok.1 ok.2
  let U' := tickets phys v G L c f r
  change 0 < U'.length at hp
  unfold result fallback
  simp only [List.length_map,show ¬(tickets phys v G L c f r).length = 0 from Nat.ne_of_gt hp,↓reduceIte]
  refine ⟨by rw [List.length_map];exact hp,?_⟩
  rw [List.length_map,Nat.mul_comm _ G.length]
  apply Nat.le_trans _ ht
  apply Nat.mul_le_mul_right
  rw [Sample.count,mapMass,Sample.count]
  apply mono
  intro t _
  by_cases he : Embeds (fun z => g z.1) phys (Appendix.jobs (graph f) (fun _ => 1))
      G L (11*c/10) t
  · have good : Complete phys v G W a T L c (f,union G f (Appendix.project t)) :=
      ⟨h,output h nd inj (Appendix.oneEmbed (ends := g) he)⟩
    simp [good]
  · rw [Sample.yes he]
    unfold Sample.bit
    split <;> omega
end Event38
