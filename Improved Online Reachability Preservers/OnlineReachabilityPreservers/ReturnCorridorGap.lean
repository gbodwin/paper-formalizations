import OnlineReachabilityPreservers.ReturnCorridorSeparation

/-! A rank gap between the two sets of attainable endpoints is inherited
under further deletion. In particular the competing exterior at cutoff
sixteen can have four steps and both radii can still be five. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Corridor
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {h k : ℕ} {rows kept : I → List V}

theorem Separated.sublist (sep : Separated rows h k) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) : Separated kept h k := by
  intro R P a b u z s t A B X Y river first last distinct hu hz hs ht
    left nx ox lx right ny oy ly size
  have old := sep (listBefore_of_sublist (ss R) (sub R) river)
    (first.lift ss sub) (last.lift ss sub) distinct ((sub P).subset hu)
    ((sub P).subset hz) ((sub P).subset hs) ((sub P).subset ht)
    (left.lift ss sub) nx ox lx (right.lift ss sub) ny oy ly size
  exact (listBefore_total ht hs (listBefore_ne old)).resolve_right fun rev =>
    lt_asymm old.2.2 (listBefore_of_sublist (ss P) (sub P) rev).2.2

/-- At each approach to a repeated parent, one rank strictly separates
all short incoming starts from all short outgoing landings. Neither
collection can be empty, since it contains the empty route. -/
theorem Separated.boundary (sep : Separated rows h k)
    {R P : I} {a b u z : V} {A B : List I}
    (river : Before rows R a b) (first : Route rows a u A) (last : Route rows z b B)
    (distinct : (R :: (A ++ P :: B)).Nodup) (hu : u ∈ rows P) (hz : z ∈ rows P)
    (size : A.length+B.length+2*h+2 ≤ k) :
    ∃ c : ℕ, (rows P).idxOf z < c ∧ c ≤ (rows P).idxOf u ∧
      (∀ s X, s ∈ rows P → Route rows u s X → X.Nodup → P ∉ X → X.length ≤ h →
        c ≤ (rows P).idxOf s) ∧
      (∀ t Y, t ∈ rows P → Route rows t z Y → Y.Nodup → P ∉ Y → Y.length ≤ h →
        (rows P).idxOf t < c) := by
  classical
  let targets := (rows P).toFinset.filter fun s =>
    ∃ X, Route rows u s X ∧ X.Nodup ∧ P ∉ X ∧ X.length ≤ h
  have home : u ∈ targets := mem_filter.mpr
    ⟨List.mem_toFinset.mpr hu,[],.nil _,by simp,by simp,by simp⟩
  obtain ⟨s,m,best⟩ := exists_min_image targets (rows P).idxOf ⟨u,home⟩
  obtain ⟨on,X,path,nx,off,bound⟩ := mem_filter.mp m
  have stop (t Y) (ht : t ∈ rows P) (r : Route rows t z Y) (nd : Y.Nodup)
      (skip : P ∉ Y) (short : Y.length ≤ h) :=
    (sep river first last distinct hu hz (List.mem_toFinset.mp on) ht path nx off bound
      r nd skip short size).2.2
  refine ⟨_,stop z [] hz (.nil _) (by simp) (by simp) (by simp),best u home,?_,stop⟩
  intro w a hit r nd skip short
  exact best w (mem_filter.mpr ⟨List.mem_toFinset.mpr hit,a,r,nd,skip,short⟩)

/-- A fixed fraction of every simple full-sixteen-free family has
radius-five separation, even after arbitrary further restrictions. -/
theorem sixteen [Fintype I] [Fintype V] (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 16) :
    ∃ mid : I → List V, (∀ i, (mid i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 400 * ∑ i, (mid i).length ∧
      ∀ out : I → List V, (∀ i, (out i).Sublist (mid i)) → Separated out 5 16 := by
  obtain ⟨mid,sub,mass,sep⟩ := separate rows ss free (show 0 < 5 by decide)
  exact ⟨mid,sub,mass,fun _ sub' => sep.sublist (fun i => (sub i).nodup (ss i)) sub'⟩

end OnlineReachabilityPreservers.Detour.Corridor
