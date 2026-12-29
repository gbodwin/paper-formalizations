import SubsetFT.ArmTie
namespace SubsetFT.ArmTie
open Rect Scale Attach
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000
variable {f : Fault 18} {d : Nat}

abbrev common (R : Rel 18) := R 0 1 ∧ R 1 2 ∧ R 2 3 ∧ R 3 4
abbrev long (R : Rel 18) :=
  R 4 7 ∧ R 7 14 ∧ R 14 15 ∧ R 15 16 ∧ R 16 17 ∧ R 17 11

/-- Every walk to the root crosses all four bridges. -/
theorem bridges (q : Walk (cut big f) (unit 18) 0 11 d) : common (live f) := by
  have need (i j : Fin 18) (lo : i.val < 4) (next : j.val = i.val+1) :
      ∀ {v a}, Walk (cut big f) (unit 18) 0 v a → i.val < v.val → live f i j := by
    intro v a r
    induction r with
    | nil => simp
    | @step u v _ _ e ih =>
      intro pos
      by_cases gt : i.val < u.val
      · exact ih gt
      have lim : ∀ x y : Fin 18, big x y → x.val < 4 → y.val ≤ x.val+1 := by decide +kernel
      have k := lim _ _ e.1 (by omega)
      have a : u = i := Fin.ext (by omega)
      have b : v = j := Fin.ext (by omega)
      exact a ▸ b ▸ e.2
  exact ⟨need 0 1 (by decide) rfl q (by decide),need 1 2 (by decide) rfl q (by decide),
    need 2 3 (by decide) rfl q (by decide),need 3 4 (by decide) rfl q (by decide)⟩

theorem available (hf : General false f) (q : Walk (cut big f) (unit 18) 0 11 d)
    (h : ¬short (live f)) : long (live f) := by
  have stemOk := bridges q
  cases f with
  | ok => exact False.elim (h ⟨trivial,trivial,trivial,trivial⟩)
  | edge x y => simp [General,single] at hf
  | vertex x =>
    have last : 11 ≠ x := by cases q with | step _ e => exact e.2.2
    have works : ∀ i : Fin 18, common (live (.vertex i)) → 11 ≠ i →
        ¬short (live (.vertex i)) → long (live (.vertex i)) := by
      simp only [common,short,long,live]
      decide +kernel
    exact works x stemOk last h
  | pair x y =>
    have works : ∀ i j : Fin 18, ¬short (live (.pair i j)) → long (live (.pair i j)) := by
      simp only [short,long,live]
      decide +kernel
    exact works x y h

theorem replace (hf : General false f) (q : Walk (cut big f) (unit 18) 0 11 d) :
    Within (cut kept f) (unit 18) 0 11 d := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bridges q
  have prefixWalk : Walk (cut kept f) (unit 18) 0 4 4 := by
    exact ((((Walk.nil.step (v := 1) ⟨by decide,h₁⟩).step (v := 2) ⟨by decide,h₂⟩).step
      (v := 3) ⟨by decide,h₃⟩).step ⟨by decide,h₄⟩)
  by_cases ok : short (live f)
  · refine ⟨8,?_,eight (fun _ _ e => e.1) q⟩
    obtain ⟨a,b,c,e⟩ := ok
    exact ((((prefixWalk.step (v := 5) ⟨by decide,a⟩).step (v := 9) ⟨by decide,b⟩).step
      (v := 10) ⟨by decide,c⟩).step ⟨by decide,e⟩)
  · refine ⟨10,?_,ten (fun _ _ e => e.1) (fun h => ok ⟨h.1.2,h.2.1.2,h.2.2.1.2,h.2.2.2.2⟩) q⟩
    obtain ⟨a,b,c,e,g,h⟩ := available hf q ok
    exact ((((((prefixWalk.step (v := 7) ⟨by decide,a⟩).step (v := 14) ⟨by decide,b⟩).step
      (v := 15) ⟨by decide,c⟩).step (v := 16) ⟨by decide,e⟩).step (v := 17)
      ⟨by decide,g⟩).step ⟨by decide,h⟩)

/-- The middle arm and the two-edge base branch to target 6 can all be
deleted, for both directions, including the intact graph and all vertex
and undirected edge failures. The proof works on arbitrary walk budgets. -/
theorem allFaults : Preserves big kept (unit 18) (productPairs terminals terminals)
    (General false) := by
  apply preserves_of_route geometry.2.2.1
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,q,le⟩
  simp [terminals] at hs ht
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact ⟨0,.nil,Nat.zero_le _⟩
  · obtain ⟨_,p,k⟩ := replace hf q
    exact ⟨_,p,Nat.le_trans k le⟩
  · obtain ⟨_,p,k⟩ := replace hf (reverseCut hf q)
    exact ⟨_,reverseCut hf p,Nat.le_trans k le⟩
  · exact ⟨0,.nil,Nat.zero_le _⟩

abbrev restriction : Rel 9 := fun u v => kept (old u) (old v)

/-- Lines 1049–1051. Even the whole restriction to the old graph has
isolated target 6. No subgraph of it can preserve the base demands. -/
theorem noExtraction : ¬∃ R : Rel 9, Sub R restriction ∧
    ∀ u, u ∈ box.S → ∀ v, v ∈ box.T → Within R (unit 9) u v (box.d u v) := by
  rintro ⟨R,sub,h⟩
  obtain ⟨_,q,_⟩ := h 0 (by decide) 6 (by decide)
  have isolated : ∀ u, ¬restriction u 6 := by decide +kernel
  cases q with
  | step _ e => exact isolated _ (sub e)

theorem counterexample : Instance36 9 1 2 ∧ box.forces false 8 ∧
    Shape false big ∧ Shape false kept ∧
    Preserves big kept (unit 18) (productPairs terminals terminals) (General false) ∧
    ¬∃ R : Rel 9, Sub R restriction ∧
      ∀ u, u ∈ box.S → ∀ v, v ∈ box.T → Within R (unit 9) u v (box.d u v) :=
  ⟨finiteInput.1,hard,geometry.1,geometry.2.1,allFaults,noExtraction⟩

end SubsetFT.ArmTie
