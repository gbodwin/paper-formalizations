import OnlineReachabilityPreservers.ZoneBerylKey

/-! Choose clear later rows, reserved terminal vertices, and protected predecessors. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Arc
variable {mid : Fin p → List (Fin n)} {C : Finset (Fin p)}

theorem omit_one {N : ℕ} (E : Finset (Fin N)) (s : Finset (Fin N))
    (one : E.card ≤ 1) (big : D+1 ≤ s.card) : ∃ g : Fin D ↪ Fin N, ∀ d, g d ∈ s ∧ g d ∉ E := by
  have enough : D ≤ (s \ E).card := by
    have : s.card ≤ (s \ E).card + E.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin D) (β := ↥(s \ E))
    (by simpa only [Fintype.card_fin,Fintype.card_coe] using enough)
  exact ⟨f.trans (Function.Embedding.subtype _),fun d => mem_sdiff.mp (f d).property⟩

theorem records (ss : ∀ i, (rows i).Nodup) (six : HalfBridgeFree (Before rows) 6)
    (rich : Rich rows mid C (D+1)) (c : Core mid core h)
    (r : Reject mid core h i y x) (clear : Clear rows i j y)
    (lt : i < j) (edge : Before mid j y z) (tail : Tail mid core j z) :
    ∃ g : Fin D ↪ Fin p, ∀ d, Record rows core h i j (g d) x y z := by
  classical
  have last := listBefore_of_sublist (ss j) (rich.sub j) edge
  let E := (pool rows C z j).filter fun a => y ∈ rows a
  have back (a) (m : a ∈ E) : Before rows a z y := by
    obtain ⟨mem,on⟩ := mem_filter.mp m
    obtain ⟨_,hit,low,_⟩ := mem_filter.mp mem
    rcases listBefore_total (paths := rows) (i := a) hit on (listBefore_ne last).symm with a|a
    · exact a
    exact (no_parallel_list_steps six (by decide) low.ne a last).elim
  have one : E.card ≤ 1 := card_le_one.mpr fun a ma b mb =>
    Classical.byContradiction fun ne => no_parallel_list_steps six (by decide) ne (back a ma) (back b mb)
  obtain ⟨g,good⟩ := omit_one E _ one (rich.many j z edge.2.1)
  refine ⟨g,fun d => ?_⟩
  obtain ⟨m,off⟩ := good d
  obtain ⟨inside,on,low,out⟩ := mem_filter.mp m
  have idle : core (g d) = [] := by
    by_contra ne
    obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil _ ne
    exact rich.active _ u ((c.sub _).subset mu) inside
  exact ⟨⟨⟨r.1,listBefore_of_sublist (ss i) (rich.sub i) r.2.1,r.2.2⟩,lt,last,
    fun u m => listBefore_of_sublist (ss _) (rich.sub _) (tail u m)⟩,clear,idle,on,low,out,
    fun hit => off (mem_filter.mpr ⟨m,hit⟩)⟩

theorem pack (ss : ∀ i, (rows i).Nodup) (six : HalfBridgeFree (Before rows) 6)
    (rich : Rich rows mid C (D+1)) (c : Core mid core h)
    (ok : ∀ i u, u ∈ core i → i ∈ wide mid L u)
    (r : Reject mid core h i y x) (many : D+1 ≤ (later mid L i y).card) :
    ∃ f : Fin D ↪ Fin p, ∀ d, ∃ g : Fin L ↪ Fin n, ∀ t, ∃ k : Fin D ↪ Fin p, ∀ s,
      Record rows core h i (f d) (k s) x y (g t) := by
  obtain ⟨F,data⟩ := slots c.ss ok many
  obtain ⟨E,one,good⟩ := exception six i y
  let bad := univ.filter fun d => F d ∈ E
  have few : bad.card ≤ 1 := card_le_one.mpr fun a ma b mb => F.injective
    (card_le_one.mp one _ (mem_filter.mp ma).2 _ (mem_filter.mp mb).2)
  obtain ⟨f,hf⟩ := omit_one bad univ few (D := D) (by simp)
  refine ⟨f.trans F,fun d => ?_⟩
  obtain ⟨lt,g,hg⟩ := data (f d)
  have clear := good _ lt (fun m => (hf d).2 (mem_filter.mpr ⟨mem_univ _,m⟩))
  exact ⟨g,fun t => records ss six rich c r clear lt (hg t).1 (hg t).2⟩

end OnlineReachabilityPreservers.Detour.Beryl
