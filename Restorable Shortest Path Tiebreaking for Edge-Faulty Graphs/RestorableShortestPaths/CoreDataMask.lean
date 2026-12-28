import RestorableShortestPaths.CoreOneFault

/-!
# Omitting entries that no active vertex reads

A proof-only mask can suppress unavailable base-path fallbacks. It
suffices to show that an active vertex and all its surviving neighbors
read the same data with or without the mask. Inactive vertices send no
search labels and take no seeds.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H bits : Nat} {s x : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {J : Key (Fin n)}
  {D U : Data n} {net : Inputs n} {base : Cell n}

def EqualAt (J : Key (Fin n)) (D U : Data n) (x : Fin n) : Prop :=
  ∀ c ∈ J.cuts, D x c.lower = U x c.lower

structure Mask (J : Key (Fin n)) (G : Graph (Fin n)) (L B : Nat) (D U : Data n) : Prop where
  subset : ∀ {x c r}, c ∈ J.cuts → U x c.lower = some r → D x c.lower = some r
  active : ∀ {x H}, H ≤ width L B → allNear J D x H = true → EqualAt J D U x
  neighbor : ∀ {x y}, allNear J D x (width L B) = true →
    (G.without J.full).adj y x → EqualAt J D U y

theorem Mask.allNear_eq (h : Mask J G L B D U)
    (x : Fin n) (hl : H ≤ width L B) : allNear J D x H = allNear J U x H := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hx
    apply List.all_eq_true.mpr
    intro c hc
    unfold query
    rw [← h.active hl hx _ hc]
    exact List.all_eq_true.mp hx c hc
  · intro hx
    apply List.all_eq_true.mpr
    intro c hc
    have hu : (query U x H c).isSome = true := List.all_eq_true.mp hx c hc
    unfold query at hu ⊢
    cases he : U x c.lower with
    | none => simp [he] at hu
    | some r =>
      rw [h.subset hc he]
      rwa [he] at hu

theorem Mask.offset_eq (h : Mask J G L B D U) : offset J D L B = offset J U L B := by
  funext x
  rw [offset,offset,← h.allNear_eq x (Nat.le_refl _)]
  split
  · rename_i hx
    rw [query,query,h.active (Nat.le_refl _) hx _ J.first_mem]
  · rfl

theorem Mask.seed_eq (h : Mask J G L B D U) (hn : Incoming G w net) :
    seed J D net L B = seed J U net L B := by
  funext x
  rw [seed,seed,← h.offset_eq]
  split
  · rename_i hh
    obtain ⟨_,hd⟩ := Option.isSome_iff_exists.mp hh
    have hx := offset_active hd
    congr 1
    unfold seeds
    apply List.flatMap_congr
    intro p hp
    have he := (incoming_survive hn J.full _ _ _).mp hp
    apply List.filterMap_congr
    intro c hc
    rw [ask,ask,h.neighbor hx he.1 _ hc]
  · rfl

theorem Mask.search_eq (h : Mask J G L B D U) (hn : Incoming G w net) :
    search J D net s bits L B = search J U net s bits L B := by
  rw [search,search,h.offset_eq,h.seed_eq hn]

theorem Mask.report_eq (h : Mask J G L B D U) (hn : Incoming G w net) :
    report J D net base s bits L B x = report J U net base s bits L B x := by
  rw [report,report,h.search_eq hn,h.allNear_eq x (show L ≤ width L B by unfold width; omega)]

end RestorableShortestPaths.Distributed.Truncated
