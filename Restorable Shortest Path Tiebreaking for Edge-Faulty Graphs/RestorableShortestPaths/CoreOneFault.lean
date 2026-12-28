import RestorableShortestPaths.CoreWindowGather

/-!
# One omitted failure

The bounded search for the key (s,e) takes only the base shortest-path
row and local ports. Ancestors can be recovered even for vertices whose
own replacement path was outside the narrower publication criterion.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H d f bits j : Nat} {s t x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e g : Arc (Fin n)}
  {net : Inputs n} {base : Cell n} {a : Label n} {r : Record n}

structure Base (G : Graph (Fin n)) (ρ : Family (Fin n)) (w : Arc (Fin n) → Int)
    (s : Fin n) (base : Cell n) : Prop where
  ok : BaseOK G ρ w s base
  valid : ∀ {x a}, base x = some a → Reach G s x

theorem live_base {S : Finset (Fin n)} {D : Nat}
    (hg : Generated G w (ρ [])) (hn : Incoming G w net) (hf : Fits G w (ρ []) bits)
    (hd : Diameter G D) (hs : s ∈ S) (hj : D + S.card - 1 ≤ j) :
    Base G ρ w s (fun x => live net bits S j x s) := by
  rw [live_eq,run_exact hg hn hf hd S hj]
  exact ⟨fun _ h => reference_hit hs h _ _,fun h => (reference_iff.mp h).2.1⟩

theorem Base.record_iff (h : Base G ρ w s base) (hg : Generated G w (ρ [])) :
    gather base H x = some r ↔ Reach G s x ∧ r = record w H (ρ [] s x) := by
  constructor
  · intro he
    have hp := Option.map_eq_some_iff.mp he
    obtain ⟨_,hh,_⟩ := hp
    have hj := h.valid hh
    exact ⟨hj,Option.some.inj (he.symm.trans (h.ok.gather hg H hj))⟩
  · rintro ⟨hj,rfl⟩
    exact h.ok.gather hg H hj

def one (e : Arc (Fin n)) : Key (Fin n) := ⟨⟨e,[]⟩,[]⟩

theorem one_legal (he : G.adj e.1 e.2) (hf : 1 ≤ f) : (one e).Legal G f := by
  intro c hc
  have hc' : c = ⟨e,[]⟩ := List.mem_singleton.mp hc
  subst c
  exact ⟨Valid.cons (by simp [Valid]) he,hf,rfl⟩

def data₀ (base : Cell n) (L B : Nat) : Data n :=
  fun x _ => gather base (stored L B) x

theorem Base.accurate (h : Base G ρ w s base) (hg : Generated G w (ρ [])) (e : Arc (Fin n))
    (L B : Nat) : Accurate (one e) G ρ w s L B (data₀ base L B) := by
  constructor
  · intro c x r hc he
    obtain rfl : c = ⟨e,[]⟩ := List.mem_singleton.mp hc
    exact (h.record_iff hg).mp he
  · intro c x hc hx
    obtain rfl : c = ⟨e,[]⟩ := List.mem_singleton.mp hc
    exact h.ok.gather hg _ (hx.1.mono (G.without_sub _))

def single (base : Cell n) (net : Inputs n) (s : Fin n) (e : Arc (Fin n)) (bits L B : Nat) :=
  search (one e) (data₀ base L B) net s bits L B

def oneReport (base : Cell n) (net : Inputs n) (s : Fin n) (e : Arc (Fin n))
    (bits L B : Nat) (x : Fin n) :=
  report (one e) (data₀ base L B) net base s bits L B x

theorem Base.one_iff (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (he : G.adj e.1 e.2) (hf : 1 ≤ f)
    (hw : Fits (G.without [e]) w (ρ [e]) bits) :
    oneReport base net s e bits L B x = some a ↔
      (one e).Eligible G ρ s x L B ∧ a = label w (ρ [e] s x) :=
  (h.accurate (hg [] (by simp [Valid]) (Nat.zero_le _)) e L B).report_iff
    (one_legal he hf) hg hn hw h.ok

theorem one_eligible :
    (one e).Eligible G ρ s x L B ↔ Reach (G.without [e]) s x ∧
      Window L (ρ [] s x) e ∧ (ρ [e] s x).length ≤ (ρ [] s x).length + B := by
  constructor
  · intro h
    exact ⟨h.joined,h.near _ (one e).first_mem,h.cap⟩
  · rintro ⟨hj,hl,hc⟩
    refine ⟨hj,?_,hc⟩
    intro c h
    obtain rfl : c = ⟨e,[]⟩ := List.mem_singleton.mp h
    exact hl

def onePlan (base : Cell n) (net : Inputs n) (s : Fin n) (e : Arc (Fin n))
    (bits L B H : Nat) : Plan n :=
  let A := single base net s e bits L B
  ⟨fun x => if (A.offset x).isSome then (A.run (L+B) x).bind Label.parent else none,
    fun x => (basePlan base).collect H x⟩

theorem Base.one_agrees (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (he : G.adj e.1 e.2) (hf : 1 ≤ f)
    (hw : Fits (G.without [e]) w (ρ [e]) bits) (L B H : Nat) :
    (onePlan base net s e bits L B H).Agrees (G.without [e]) (ρ [e]) s
      ((one e).Region G ρ s L B) H := by
  have hg₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  have hJ := one_legal he hf
  have ha := h.accurate hg₀ e L B
  let A := single base net s e bits L B
  intro x hx
  have hx₀ := hx.1.mono (G.without_sub _)
  cases hd : A.offset x with
  | none =>
    have hav : Avoids (ρ [] s x) e := by
      by_contra hn
      have hh : ∀ c ∈ (one e).cuts, ¬ Avoids (ρ c.lower s x) c.edge := by
        intro c hc
        obtain rfl : c = ⟨e,[]⟩ := List.mem_singleton.mp hc
        exact hn
      obtain ⟨d,hd'⟩ := ha.region_active hJ hg.rpts hx hh
      cases hd.symm.trans hd'
    have heq := hg.stable [] (by simp [Valid]) hf e he s x hav
    refine .inl ⟨?_,?_⟩
    · simp [onePlan,show (single base net s e bits L B).offset x = none from hd]
    · exact heq ▸ (h.ok.agrees hg₀ H).collect hx₀
  | some d =>
    have ht : A.run (L+B) x = some (label w (ρ [e] s x)) :=
      (ha.covered hJ hg hn).exact (ha.sound_search hJ hg hn hw) hx hd
    rcases link_or_root (hg _ hJ.valid hJ.length) hx.1 with rfl | ⟨y,hl⟩
    · have hh := (ha.near (by unfold stored;omega) (offset_active hd) (one e).first_mem).touch
      change ¬ Avoids (ρ [] s s) e at hh
      rw [hg₀.scheme.self] at hh
      exact (hh avoids_nil).elim
    refine .inr ⟨y,?_,hx.prev hl,hl⟩
    have heq : ρ [e] s x = ρ [e] s y ++ [(y,x)] := hl.path
    change (if (A.offset x).isSome then (A.run (L+B) x).bind Label.parent else none) = some y
    simp [hd,ht,label,heq]

def oneRecord (base : Cell n) (net : Inputs n) (s : Fin n) (e : Arc (Fin n))
    (bits L B H : Nat) (x : Fin n) :=
  (oneReport base net s e bits L B x).map fun a =>
    Record.mk a ((onePlan base net s e bits L B H).collect H x)

theorem Base.one_record (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (he : G.adj e.1 e.2) (hf : 1 ≤ f)
    (hw : Fits (G.without [e]) w (ρ [e]) bits) :
    oneRecord base net s e bits L B H x = some r ↔
      (one e).Eligible G ρ s x L B ∧ r = record w H (ρ [e] s x) := by
  have hh := h.one_agrees hg hn he hf hw L B H
  rw [oneRecord,Option.map_eq_some_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨ht,rfl⟩ := (h.one_iff hg hn he hf hw).mp ha
    rw [hh.collect ht.region]
    exact ⟨ht,rfl⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨_,(h.one_iff hg hn he hf hw).mpr ⟨ht,rfl⟩,by rw [hh.collect ht.region];rfl⟩

end RestorableShortestPaths.Distributed.Truncated
