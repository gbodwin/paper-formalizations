import OnlineReachabilityPreservers.FullDisjointUnion

/-! Exact row lengths and vertex degrees in disjoint unions. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem finSumListRows_left {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (i : Fin p) :
    finSumListRows left right (i.castAdd q) = (left i).map (Fin.castAdd v) := by
  have decode := finSumFinEquiv.symm_apply_apply (Sum.inl i : Fin p ⊕ Fin q)
  rw [finSumFinEquiv_apply_left] at decode
  simp [finSumListRows, decode, sumListRows, List.map_map, Function.comp_def]

theorem finSumListRows_right {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (i : Fin q) :
    finSumListRows left right (i.natAdd p) = (right i).map (Fin.natAdd n) := by
  have decode := finSumFinEquiv.symm_apply_apply (Sum.inr i : Fin p ⊕ Fin q)
  rw [finSumFinEquiv_apply_right] at decode
  simp [finSumListRows, decode, sumListRows, List.map_map, Function.comp_def]

theorem finSumCastAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.castAdd b ≠ j.natAdd a := by
  intro same
  have values := congrArg Fin.val same
  simp only [Fin.val_castAdd, Fin.val_natAdd] at values
  have bound := i.isLt
  omega

theorem finSumListRows_degree_left {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (x : Fin n) :
    (occurrences (fun i => (finSumListRows left right i).toFinset) (x.castAdd v)).card =
      (occurrences (fun i => (left i).toFinset) x).card := by
  let embed : Fin p ↪ Fin (p + q) := ⟨Fin.castAdd q, Fin.castAdd_injective _ _⟩
  have support : occurrences (fun i => (finSumListRows left right i).toFinset) (x.castAdd v) =
      (occurrences (fun i => (left i).toFinset) x).map embed := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [mem_occurrences, List.mem_toFinset, finSumListRows_left, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, on, eq⟩
        have same := Fin.castAdd_injective _ _ eq
        exact ⟨j, same ▸ on, rfl⟩
      · rintro ⟨k, on, eq⟩
        have same := Fin.castAdd_injective _ _ eq
        exact ⟨x, same ▸ on, rfl⟩
    · simp only [mem_occurrences, List.mem_toFinset, finSumListRows_right, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, _, eq⟩
        exact (finSumCastAdd_ne_natAdd x y eq.symm).elim
      · rintro ⟨k, _, eq⟩
        exact (finSumCastAdd_ne_natAdd k j eq).elim
  rw [support, card_map]

theorem finSumListRows_degree_right {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (x : Fin v) :
    (occurrences (fun i => (finSumListRows left right i).toFinset) (x.natAdd n)).card =
      (occurrences (fun i => (right i).toFinset) x).card := by
  let embed : Fin q ↪ Fin (p + q) := ⟨Fin.natAdd p, Fin.natAdd_injective _ _⟩
  have support : occurrences (fun i => (finSumListRows left right i).toFinset) (x.natAdd n) =
      (occurrences (fun i => (right i).toFinset) x).map embed := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [mem_occurrences, List.mem_toFinset, finSumListRows_left, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, _, eq⟩
        exact (finSumCastAdd_ne_natAdd y x eq).elim
      · rintro ⟨k, _, eq⟩
        exact (finSumCastAdd_ne_natAdd j k eq.symm).elim
    · simp only [mem_occurrences, List.mem_toFinset, finSumListRows_right, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, on, eq⟩
        have same := Fin.natAdd_injective _ _ eq
        exact ⟨j, same ▸ on, rfl⟩
      · rintro ⟨k, on, eq⟩
        have same := Fin.natAdd_injective _ _ eq
        exact ⟨x, same ▸ on, rfl⟩
  rw [support, card_map]


/-- Disjoint union preserves a common exact row length and vertex degree. -/
theorem finSumListRows_regular {n₁ n₂ p₁ p₂ cutoff length degree : ℕ}
    (left : Fin p₁ → List (Fin n₁)) (right : Fin p₂ → List (Fin n₂))
    (distinctL : Function.Injective left) (distinctR : Function.Injective right)
    (wellL : ∀ i, left i ≠ [] ∧ (left i).Nodup) (wellR : ∀ i, right i ≠ [] ∧ (right i).Nodup)
    (freeL : BridgeFree (Before left) cutoff) (freeR : BridgeFree (Before right) cutoff)
    (lengthL : ∀ i, (left i).length = length) (lengthR : ∀ i, (right i).length = length)
    (degreeL : ∀ v, (occurrences (fun i => (left i).toFinset) v).card = degree)
    (degreeR : ∀ v, (occurrences (fun i => (right i).toFinset) v).card = degree) :
    let rows := finSumListRows left right
    Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧ BridgeFree (Before rows) cutoff ∧
      ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree := by
  obtain ⟨distinct, valid, free, _⟩ :=
    finSumListRows_full left right distinctL distinctR wellL wellR freeL freeR
  refine ⟨distinct, fun i => ⟨(valid i).2, ?_⟩, free, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [finSumListRows_left, List.length_map, lengthL]
    · rw [finSumListRows_right, List.length_map, lengthR]
  · apply Fin.addCases
    · intro x
      rw [finSumListRows_degree_left, degreeL]
    · intro x
      rw [finSumListRows_degree_right, degreeR]

end OnlineReachabilityPreservers
