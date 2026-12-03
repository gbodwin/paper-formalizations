import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import OnlineReachabilityPreservers.FrozenBoundaryCases
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning
import OnlineReachabilityPreservers.PrimeMomentFullRows
import OnlineReachabilityPreservers.RepeatedRegularPaths

/-! A worst-case bound for subsequence cleaning and an exact-mass replacement for the same example. -/

namespace OnlineReachabilityPreservers

open Finset

private theorem shifted_geometric_sum_le_four (n a : ℕ) :
    (∑ i : Fin n, if a ≤ i.val then (3/4:ℝ)^(i.val - a) else 0) ≤ 4 := by
  let active := (univ : Finset (Fin n)).filter (fun i => a ≤ i.val)
  let offset (i : Fin n) := i.val - a
  have injective : Set.InjOn offset ↑active := by
    intro i iOn j jOn equal
    have iGe := (mem_filter.mp iOn).2
    have jGe := (mem_filter.mp jOn).2
    change i.val - a = j.val - a at equal
    exact Fin.ext (by omega)
  have fits : active.image offset ⊆ range n := by
    intro k on
    obtain ⟨i,_,rfl⟩ := mem_image.mp on
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt i.isLt)
  have geom : ∀ t : ℕ, (∑ i ∈ range t, (3/4:ℝ)^i) = 4*(1-(3/4:ℝ)^t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  calc
    _ = ∑ i ∈ active, (3/4:ℝ)^(offset i) := (sum_filter _ _).symm
    _ = ∑ j ∈ active.image offset, (3/4:ℝ)^j := (sum_image injective).symm
    _ ≤ ∑ j ∈ range n, (3/4:ℝ)^j := sum_le_sum_of_subset_of_nonneg fits (fun _ _ _ => by positivity)
    _ ≤ 4 := by rw [geom]; linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) n]

private theorem real_halves_le_product_geometric {small large : ℕ} (order : small ≤ large) :
    (1/2:ℝ)^large ≤ (3/4:ℝ)^small*(3/4:ℝ)^large := by
  have mono : (3/4:ℝ)^large ≤ (3/4:ℝ)^small :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) order
  calc
    _ ≤ ((3/4:ℝ)^2)^large := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3/4:ℝ)^large*(3/4:ℝ)^large := by
      rw [← pow_mul, Nat.mul_comm 2 large, pow_mul, pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right mono (by positivity)

private theorem dyadic_profile_weight {m volume factor mean : ℝ} {anchor n : ℕ}
    (volumeNonneg : 0 ≤ volume) (factorNonneg : 0 ≤ factor)
    (order : anchor ≤ n) (reference : mean ≤ factor*(2:ℝ)^anchor)
    (cap : m*(2:ℝ)^n ≤ volume*factor*mean) :
    m ≤ (volume*factor^2)*(1/2:ℝ)^(n-anchor) := by
  have high : m*(2:ℝ)^n ≤ (volume*factor^2)*(2:ℝ)^anchor := by
    calc
      _ ≤ volume*factor*mean := cap
      _ ≤ volume*factor*(factor*(2:ℝ)^anchor) :=
        mul_le_mul_of_nonneg_left reference (mul_nonneg volumeNonneg factorNonneg)
      _ = _ := by ring
  have argument : m*(2:ℝ)^(n-anchor) ≤ volume*factor^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^anchor)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel order]
    exact high
  have goal := (le_div_iff₀ (by positivity : 0<(2:ℝ)^(n-anchor))).mpr argument
  rw [one_div_pow, mul_one_div]
  exact goal

/-- Equal-mass dyadic profiles can contribute only a bounded total
to a family whose degrees and lengths remain within a fixed factor
of their respective global averages. -/
private theorem dyadic_profile_mass_bound {n : ℕ} (mass : Fin n → Fin n → ℝ)
    {volume factor meanL meanD : ℝ} (volPos : 0 ≤ volume) (factorPos : 0 ≤ factor)
    (nonneg : ∀ i j, 0 ≤ mass i j)
    (lower : ∀ i j, 0 < mass i j → meanL ≤ factor*(2:ℝ)^i.val ∧ meanD ≤ factor*(2:ℝ)^j.val)
    (lengthCap : ∀ i j, mass i j*(2:ℝ)^i.val ≤ volume*factor*meanL)
    (degreeCap : ∀ i j, mass i j*(2:ℝ)^j.val ≤ volume*factor*meanD) :
    (∑ i, ∑ j, mass i j) ≤ 16*volume*factor^2 := by
  classical
  let activeL := (univ : Finset (Fin n)).filter (fun i => ∃ j, 0 < mass i j)
  let activeD := (univ : Finset (Fin n)).filter (fun j => ∃ i, 0 < mass i j)
  by_cases present : activeL.Nonempty
  · obtain ⟨i0,iOn⟩ := show activeL.Nonempty from present
    obtain ⟨j0,positive⟩ := (mem_filter.mp iOn).2
    have presentD : activeD.Nonempty := ⟨j0,mem_filter.mpr ⟨mem_univ _,i0,positive⟩⟩
    let a := activeL.min' present
    let b := activeD.min' presentD
    obtain ⟨j,atA⟩ := (mem_filter.mp (min'_mem activeL present)).2
    obtain ⟨i,atB⟩ := (mem_filter.mp (min'_mem activeD presentD)).2
    have meanLCap := (lower a j atA).1
    have meanDCap := (lower i b atB).2
    let weightL (i : Fin n) := if a.val ≤ i.val then (3/4:ℝ)^(i.val - a.val) else 0
    let weightD (j : Fin n) := if b.val ≤ j.val then (3/4:ℝ)^(j.val-b.val) else 0
    let coefficient := volume*factor^2
    have coefNonneg : 0 ≤ coefficient := by dsimp [coefficient]; positivity
    have nonnegL (i : Fin n) : 0 ≤ weightL i := by dsimp [weightL]; split <;> positivity
    have nonnegD (j : Fin n) : 0 ≤ weightD j := by dsimp [weightD]; split <;> positivity
    have big (i j : Fin n) : mass i j ≤ coefficient*(weightL i*weightD j) := by
      by_cases occupied : 0 < mass i j
      · have aLe : a.val ≤ i.val := min'_le activeL i (mem_filter.mpr ⟨mem_univ _,j,occupied⟩)
        have bLe : b.val ≤ j.val := min'_le activeD j (mem_filter.mpr ⟨mem_univ _,i,occupied⟩)
        simp only [weightL,weightD,aLe,bLe,ite_true]
        rcases le_total (i.val - a.val) (j.val-b.val) with order | order
        · exact (dyadic_profile_weight volPos factorPos bLe meanDCap (degreeCap i j)).trans
            (mul_le_mul_of_nonneg_left (real_halves_le_product_geometric order) coefNonneg)
        · refine (dyadic_profile_weight volPos factorPos aLe meanLCap (lengthCap i j)).trans
            (mul_le_mul_of_nonneg_left ?_ coefNonneg)
          rw [mul_comm]
          exact real_halves_le_product_geometric order
      · rw [le_antisymm (not_lt.mp occupied) (nonneg i j)]
        exact mul_nonneg coefNonneg (mul_nonneg (nonnegL i) (nonnegD j))
    have weightB : (∑ i, weightL i)*(∑ j, weightD j) ≤ (4:ℝ)*4 :=
      mul_le_mul (shifted_geometric_sum_le_four n a.val) (shifted_geometric_sum_le_four n b.val)
        (sum_nonneg fun v _ => nonnegD v) (by norm_num)
    calc
      _ ≤ ∑ i, ∑ j, coefficient*(weightL i*weightD j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => big i j
      _ = coefficient*((∑ i, weightL i)*(∑ j, weightD j)) := by
        simp_rw [← mul_sum, ← sum_mul]
      _ ≤ coefficient*(4*4) := mul_le_mul_of_nonneg_left weightB coefNonneg
      _ = _ := by dsimp [coefficient]; ring
  · have empty (i j : Fin n) : mass i j = 0 := by
      apply le_antisymm _ (nonneg i j)
      by_contra! positive
      exact present ⟨i,mem_filter.mpr ⟨mem_univ _,j,positive⟩⟩
    simp [empty,volPos,mul_nonneg, sq_nonneg]

/-- Subsequence deletion in equally weighted dyadic blocks has bounded
retained mass. The averages refer to the entire output, with empty
rows and unused vertices ignored. -/
private theorem dyadic_block_sublist_mass_bound {n : ℕ}
    {I V : Fin n → Fin n → Type*}
    [∀ i j, Fintype (I i j)] [∀ i j, Fintype (V i j)] [∀ i j, DecidableEq (V i j)]
    (rows kept : ∀ i j, I i j → List (V i j))
    (simple : ∀ i j r, (rows i j r).Nodup)
    (sub : ∀ i j r, (kept i j r).Sublist (rows i j r))
    (width : ∀ i j r, (rows i j r).length ≤ 2^(i.val+1))
    (degree : ∀ i j v, (occurrences (fun r => (rows i j r).toFinset) v).card ≤ 2^j.val)
    (volume : ℝ) (volNonneg : 0 ≤ volume)
    (budgetI : ∀ i j, (Fintype.card (I i j):ℝ)*2^(i.val+1) ≤ volume)
    (budgetV : ∀ i j, (Fintype.card (V i j):ℝ)*2^j.val ≤ volume)
    (factor meanL meanD : ℝ) (factorNonneg : 0 ≤ factor)
    (meanLNonneg : 0 ≤ meanL) (meanDNonneg : 0 ≤ meanD)
    (capsL : ∀ i j r, kept i j r ≠ [] →
      meanL ≤ factor*(kept i j r).length ∧ ((kept i j r).length:ℝ) ≤ factor*meanL)
    (capsD : ∀ i j v, 0 < (occurrences (fun r => (kept i j r).toFinset) v).card →
      meanD ≤ factor*(occurrences (fun r => (kept i j r).toFinset) v).card ∧
      ((occurrences (fun r => (kept i j r).toFinset) v).card:ℝ) ≤ factor*meanD) :
    (∑ i, ∑ j, ∑ r, ((kept i j r).length:ℝ)) ≤ 16*volume*factor^2 := by
  classical
  let mass (i j : Fin n) := ∑ r, ((kept i j r).length:ℝ)
  let deg (i j : Fin n) (v : V i j) := (occurrences (fun r => (kept i j r).toFinset) v).card
  have retainedWidth (i j r) : (kept i j r).length ≤ 2^(i.val+1) :=
    (sub i j r).length_le.trans (width i j r)
  have retainedDegree (i j v) : deg i j v ≤ 2^j.val := by
    apply le_trans _ (degree i j v)
    apply card_le_card
    intro r on
    apply mem_occurrences.mpr
    have h := (mem_occurrences (marks := fun k => (kept i j k).toFinset)).mp on
    exact List.mem_toFinset.mpr ((sub i j r).subset (List.mem_toFinset.mp h))
  have doubleCount (i j : Fin n) : mass i j = ∑ v, (deg i j v:ℝ) := by
    have h := sum_occurrences (fun r => (kept i j r).toFinset)
    simp only [List.toFinset_card_of_nodup ((sub i j _).nodup (simple i j _))] at h
    dsimp [mass,deg]
    exact_mod_cast h.symm
  apply dyadic_profile_mass_bound mass volNonneg factorNonneg (fun i j => by
    dsimp [mass]
    positivity) (meanL := meanL/2) (meanD := meanD)
  · intro i j positive
    obtain ⟨r,_,rowPos⟩ := exists_lt_of_sum_lt (by simpa using positive :
      (∑ _r : I i j, (0:ℝ)) < ∑ r, ((kept i j r).length:ℝ))
    have row := (capsL i j r (by intro e; simp [e] at rowPos)).1
    have rowB : ((kept i j r).length:ℝ) ≤ (2:ℝ)^i.val*2 := by
      rw [← pow_succ]
      exact_mod_cast retainedWidth i j r
    rw [doubleCount i j] at positive
    obtain ⟨v,_,degPos⟩ := exists_lt_of_sum_lt (by simpa using positive :
      (∑ _v : V i j, (0:ℝ)) < ∑ v, (deg i j v:ℝ))
    have vertex := (capsD i j v (by exact_mod_cast degPos)).1
    have vertexB : (deg i j v:ℝ) ≤ (2:ℝ)^j.val := by exact_mod_cast retainedDegree i j v
    constructor
    · linarith only [row.trans (mul_le_mul_of_nonneg_left rowB factorNonneg)]
    · exact vertex.trans (mul_le_mul_of_nonneg_left vertexB factorNonneg)
  · intro i j
    have bound : mass i j ≤ (Fintype.card (I i j):ℝ)*(factor*meanL) := calc
      _ ≤ ∑ _r : I i j, factor*meanL := sum_le_sum fun r _ => by
        by_cases occupied : kept i j r = []
        · simpa [occupied] using mul_nonneg factorNonneg meanLNonneg
        · exact (capsL i j r occupied).2
      _ = _ := by simp
    have prod : mass i j * (2:ℝ)^(i.val+1) ≤ volume*(factor*meanL) := calc
      _ ≤ (Fintype.card (I i j):ℝ)*(factor*meanL)*2^(i.val+1) :=
        mul_le_mul_of_nonneg_right bound (by positivity)
      _ = ((Fintype.card (I i j):ℝ)*2^(i.val+1))*(factor*meanL) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (budgetI i j) (mul_nonneg factorNonneg meanLNonneg)
    rw [pow_succ] at prod
    linarith only [prod]
  · intro i j
    have bound : mass i j ≤ (Fintype.card (V i j):ℝ)*(factor*meanD) := calc
      _ = ∑ v, (deg i j v:ℝ) := doubleCount i j
      _ ≤ ∑ _v : V i j, factor*meanD := sum_le_sum fun v _ => by
        by_cases occupied : 0 < deg i j v
        · exact (capsD i j v occupied).2
        · have empty : deg i j v = 0 := by omega
          simpa [empty] using mul_nonneg factorNonneg meanDNonneg
      _ = _ := by simp
    calc
      _ ≤ (Fintype.card (V i j):ℝ)*(factor*meanD)*2^j.val :=
        mul_le_mul_of_nonneg_right bound (by positivity)
      _ = ((Fintype.card (V i j):ℝ)*2^j.val)*(factor*meanD) := by ring
      _ ≤ volume*(factor*meanD) :=
        mul_le_mul_of_nonneg_right (budgetV i j) (mul_nonneg factorNonneg meanDNonneg)
      _ = _ := by ring

private theorem sigma_mk_injective {B : Type*} {W : B → Type*} (b : B) :
    Function.Injective (Sigma.mk b : W b → Σ b, W b) :=
  fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2

private def taggedRows {B : Type*} {I V : B → Type*} (rows : ∀ b, I b → List (V b)) :
    (Σ b, I b) → List (Σ b, V b)
  | ⟨b,i⟩ => (rows b i).map (Sigma.mk b)

private theorem taggedRows_support {B : Type*} {I V : B → Type*} {rows : ∀ b, I b → List (V b)}
    {r : Σ b, I b} {v : Σ b, V b} (h : v ∈ taggedRows rows r) : v.1 = r.1 := by
  obtain ⟨x,_,eq⟩ := List.mem_map.mp h
  exact (congrArg Sigma.fst eq).symm

/-- A full bridge in a disjoint tagged union lies in one component. -/
private theorem taggedRows_full_free {B : Type*} [DecidableEq B] {I V : B → Type*}
    [∀ b, DecidableEq (V b)] {rows : ∀ b, I b → List (V b)}
    (simple : ∀ b i, (rows b i).Nodup)
    (free : ∀ b d, IsEmpty (Bridge (SourceAudit.BeforeIn (rows b)) d))
    (d : ℕ) : IsEmpty (Bridge (SourceAudit.BeforeIn (taggedRows rows)) d) := by
  classical
  refine ⟨fun bridge => ?_⟩
  let b := bridge.river.1
  have vertexTag (j : Fin (d+2)) : (bridge.vertex j).1 = b := by
    induction j using Fin.induction with
    | zero => exact taggedRows_support bridge.riverStep.1
    | succ j previous =>
      exact (taggedRows_support (bridge.arcStep j).2.1).trans
        ((taggedRows_support (bridge.arcStep j).1).symm.trans previous)
  have rowTag (j : Fin (d+1)) : (bridge.arc j).1 = b :=
    (taggedRows_support (bridge.arcStep j).1).symm.trans (vertexTag j.castSucc)
  have recoveryV (j : Fin (d+2)) : ∃ v : V b, (Sigma.mk b v) = bridge.vertex j := by
    have tag := vertexTag j
    cases h : bridge.vertex j with
    | mk label v =>
      rw [h] at tag
      change label = b at tag
      subst label
      exact ⟨v,rfl⟩
  have recoveryI (j : Fin (d+1)) : ∃ r : I b, (Sigma.mk b r) = bridge.arc j := by
    have tag := rowTag j
    cases h : bridge.arc j with
    | mk label r =>
      rw [h] at tag
      change label = b at tag
      subst label
      exact ⟨r,rfl⟩
  have recoveryR : Sigma.mk b bridge.river.2 = bridge.river := Sigma.eta _
  let vertex j := (recoveryV j).choose
  let arc j := (recoveryI j).choose
  have steps {i : I b} {x y : V b}
      (h : SourceAudit.BeforeIn (taggedRows rows) (Sigma.mk b i) (Sigma.mk b x) (Sigma.mk b y)) :
      SourceAudit.BeforeIn (rows b) i x y := by
    let inhabited : Nonempty (V b) := ⟨x⟩
    let project := @Function.invFun _ _ inhabited (Sigma.mk b : V b → Σ b, V b)
    have back : Function.LeftInverse project (Sigma.mk b) := @Function.leftInverse_invFun (V b) (Sigma V) inhabited (Sigma.mk b) (sigma_mk_injective b)
    have undo : (taggedRows rows (Sigma.mk b i)).map project = rows b i := by
      simp only [taggedRows, List.map_map, back.comp_eq_id, List.map_id_fun, id_eq]
    simpa only [SourceAudit.BeforeIn, undo, back x, back y] using
      listBefore_map project (undo.symm ▸ simple b i) h
  exact (free b d).false
    { vertex := vertex
      arc := arc
      river := bridge.river.2
      distinctVertices := fun i j eq => bridge.distinctVertices
        ((recoveryV i).choose_spec.symm.trans ((congrArg (Sigma.mk b) eq).trans
          (recoveryV j).choose_spec))
      distinctArcs := fun i j eq => bridge.distinctArcs
        ((recoveryI i).choose_spec.symm.trans ((congrArg (Sigma.mk b) eq).trans
          (recoveryI j).choose_spec))
      river_ne_arc := fun i eq => bridge.river_ne_arc i
        (recoveryR.symm.trans ((congrArg (Sigma.mk b) eq).trans (recoveryI i).choose_spec))
      riverStep := steps (by
        rw [recoveryR, (recoveryV 0).choose_spec, (recoveryV _).choose_spec]
        exact bridge.riverStep)
      arcStep := fun i => steps (by
        rw [(recoveryI i).choose_spec, (recoveryV i.castSucc).choose_spec, (recoveryV i.succ).choose_spec]
        exact bridge.arcStep i) }

private theorem taggedRows_valid {B : Type*} {I V : B → Type*}
    {rows : ∀ b, I b → List (V b)}
    (valid : ∀ b i, rows b i ≠ [] ∧ (rows b i).Nodup)
    (distinct : ∀ b, Function.Injective (rows b)) :
    (∀ r, taggedRows rows r ≠ [] ∧ (taggedRows rows r).Nodup) ∧
    Function.Injective (taggedRows rows) := by
  constructor
  · rintro ⟨b,i⟩
    exact ⟨by simpa [taggedRows] using (valid b i).1,
      (valid b i).2.map (sigma_mk_injective b)⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ eq
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (valid b i).1
    have on : Sigma.mk b v ∈ taggedRows rows (Sigma.mk c j) :=
      eq ▸ (List.mem_map_of_mem hv : Sigma.mk b v ∈ taggedRows rows (Sigma.mk b i))
    have sameTag : b = c := taggedRows_support on
    subst c
    exact congrArg (Sigma.mk b) (distinct b
      ((List.map_injective_iff.mpr (sigma_mk_injective b)) eq))

private theorem taggedRows_occurrences {B : Type*} [DecidableEq B] {I V : B → Type*}
    [Fintype B] [∀ b, Fintype (I b)] [∀ b, DecidableEq (V b)] {rows : ∀ b, I b → List (V b)}
    (b : B) (v : V b) :
    (occurrences (fun r => (taggedRows rows r).toFinset) (Sigma.mk b v)).card =
      (occurrences (fun r => (rows b r).toFinset) v).card := by
  classical
  let inject : I b ↪ Sigma I := ⟨Sigma.mk b,sigma_mk_injective b⟩
  rw [← card_map (f := inject)]
  congr 1
  ext r
  constructor
  · intro on
    have member := List.mem_toFinset.mp
      ((mem_occurrences (marks := fun r => (taggedRows rows r).toFinset)).mp on)
    have tag : b = r.1 := taggedRows_support member
    rcases r with ⟨c,i⟩
    change b = c at tag
    subst c
    apply mem_map.mpr
    refine ⟨i,mem_occurrences.mpr (List.mem_toFinset.mpr ?_),rfl⟩
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp member
    exact (sigma_mk_injective b eq) ▸ hw
  · intro on
    obtain ⟨i,hi,rfl⟩ := mem_map.mp on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun r => (rows b r).toFinset)).mp hi))))

private def profileWidth {n : ℕ} (i : Fin n) : ℕ := 2^(i.val+1)
private def profileDegree {n : ℕ} (j : Fin n) : ℕ := 2^j.val
private def profileCopies {n : ℕ} (i j : Fin n) : ℕ := 2^(2*n-(i.val+1+j.val))
private abbrev ProfileIndex {n : ℕ} (q : ℕ) (i j : Fin n) : Type :=
  Σ _ : Fin (profileCopies i j), Fin (profileDegree j*q^2)
private abbrev ProfileVertex {n : ℕ} (q : ℕ) (i j : Fin n) : Type :=
  Σ _ : Fin (profileCopies i j), Fin (profileWidth i*q^2)

private theorem profile_budget {n q : ℕ} (i j : Fin n) :
    Fintype.card (ProfileIndex q i j)*profileWidth i = 2^(2*n)*q^2 ∧
      Fintype.card (ProfileVertex q i j)*profileDegree j = 2^(2*n)*q^2 := by
  have rowCount : Fintype.card (ProfileIndex q i j) = profileCopies i j * (profileDegree j*q^2) := by
    rw [Fintype.card_sigma]
    simp
  have vertexCount : Fintype.card (ProfileVertex q i j) = profileCopies i j * (profileWidth i*q^2) := by
    rw [Fintype.card_sigma]
    simp
  rw [rowCount,vertexCount]
  unfold profileWidth profileDegree profileCopies
  have exp : (2*n - (i.val+1+j.val))+(i.val+1+j.val) = 2*n := by
    apply Nat.sub_add_cancel
    have := i.isLt
    have := j.isLt
    omega
  constructor <;>
    calc
      _ = (2^(2*n-(i.val+1+j.val)) * (2^(i.val+1)*2^j.val))*q^2 := by ac_rfl
      _ = _ := by rw [← pow_add,← pow_add,exp]

/-- Regular equal-mass profiles are realizable with all-size full exclusion. -/
private theorem exists_dyadic_full_profiles {n q : ℕ} [Fact (Nat.Prime q)]
    (room : 2^(3*n)<q) :
    ∃ rows : ∀ i j : Fin n, ProfileIndex q i j → List (ProfileVertex q i j),
      (∀ i j, Function.Injective (rows i j)) ∧
      (∀ i j r, rows i j r ≠ [] ∧ (rows i j r).Nodup ∧
        (rows i j r).length = profileWidth i) ∧
      (∀ i j d, IsEmpty (Bridge (SourceAudit.BeforeIn (rows i j)) d)) ∧
      (∀ i j v, (occurrences (fun r => (rows i j r).toFinset) v).card = profileDegree j) := by
  classical
  have localBlocks (i j : Fin n) :
      ∃ rows : Fin (profileDegree j*q^2) → List (Fin (profileWidth i*q^2)),
        Function.Injective rows ∧
        (∀ r, rows r ≠ [] ∧ (rows r).Nodup ∧ (rows r).length = profileWidth i) ∧
        (∀ d, IsEmpty (Bridge (SourceAudit.BeforeIn rows) d)) ∧
        (∀ v, (occurrences (fun r => (rows r).toFinset) v).card = profileDegree j) := by
    have big : profileWidth i * profileDegree j^2 ≤ 2^(3*n) := by
      dsimp [profileWidth,profileDegree]
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := i.isLt; have := j.isLt; omega)
    obtain ⟨rows,distinct,valid,free,_,deg,_⟩ :=
      prime_quadratic_moment_rows_all_free q (layers := profileWidth i) (slopes := profileDegree j)
        (by
          rw [profileWidth,pow_succ]
          have : 0 < 2^i.val := by positivity
          omega)
        (by unfold profileDegree; positivity) (big.trans_lt room)
    exact ⟨rows,distinct,valid,free,deg⟩
  choose block distinct valid free degree using localBlocks
  let rows i j := taggedRows (fun _ : Fin (profileCopies i j) => block i j)
  have copied (i j : Fin n) := taggedRows_valid
    (rows := fun _ : Fin (profileCopies i j) => block i j)
    (fun _ r => ⟨(valid i j r).1,(valid i j r).2.1⟩) (fun _ => distinct i j)
  refine ⟨rows,fun i j => (copied i j).2,?_,?_,?_⟩
  · intro i j r
    exact ⟨((copied i j).1 r).1,((copied i j).1 r).2,
      by rcases r with ⟨c,r⟩; simpa [rows,taggedRows] using (valid i j r).2.2⟩
  · intro i j d
    exact taggedRows_full_free (fun _ r => (valid i j r).2.1) (fun _ => free i j) d
  · rintro i j ⟨c,v⟩
    exact (taggedRows_occurrences (rows := fun _ : Fin (profileCopies i j) => block i j) c v).trans
      (degree i j v)

/-- A family with no full bridge at any size for which fixed-factor
output-average regularization by subsequences retains at most a
constant times the inverse square of the logarithm of the input mass.
Rows may be discarded by replacing them with empty lists.
The upper bound allows any joint positive scales satisfying the caps.
The same budgets admit a regular replacement of equal mass, with all four
bounds at both the input and output averages. -/
theorem exists_full_free_dyadic_sublist_obstruction_and_repacking (n : ℕ) (levels : 0 < n) :
    ∃ (I V : Type) (finiteI : Fintype I) (finiteV : Fintype V) (eqV : DecidableEq V),
      letI := finiteI
      letI := finiteV
      letI := eqV
      ∃ rows : I → List V,
        Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
        (∀ d, IsEmpty (Bridge (SourceAudit.BeforeIn rows) d)) ∧
        let M := ∑ i, (rows i).length
        2^(2*n) ≤ M ∧ Fintype.card I ≤ M ∧ Fintype.card V ≤ M ∧
        (∃ v ≤ Fintype.card V, ∃ p ≤ Fintype.card I,
          ∃ clean : Fin p → List (Fin v),
            Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
            (∀ d, IsEmpty (Bridge (SourceAudit.BeforeIn clean) d)) ∧
            (∑ i, (clean i).length) = M ∧ listOutputAverageCaps clean ∧
            frozenListCaps (Fintype.card V) (Fintype.card I) M clean) ∧
        ∀ (kept : I → List V), (∀ i, (kept i).Sublist (rows i)) →
          ∀ (factor meanL meanD : ℝ), 0 ≤ factor → 0 ≤ meanL → 0 ≤ meanD →
          (∀ r, kept r ≠ [] →
            meanL ≤ factor*(kept r).length ∧ ((kept r).length:ℝ) ≤ factor*meanL) →
          (∀ v, 0 < (occurrences (fun r => (kept r).toFinset) v).card →
            meanD ≤ factor*(occurrences (fun r => (kept r).toFinset) v).card ∧
            ((occurrences (fun r => (kept r).toFinset) v).card:ℝ) ≤ factor*meanD) →
          (∑ i, ((kept i).length:ℝ))*(1+(Nat.log 2 M:ℝ))^2 ≤ 2704*factor^2*M := by
  classical
  obtain ⟨q,prime,room,qBound⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(3*n)) (by positivity)
  let primeFact : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨localRows,distinct,valid,free,degree⟩ := @exists_dyadic_full_profiles n q primeFact room
  let B := Fin n × Fin n
  let I : B → Type := fun s => ProfileIndex q s.1 s.2
  let V : B → Type := fun s => ProfileVertex q s.1 s.2
  let rows := taggedRows (I := I) (V := V) (fun s => localRows s.1 s.2)
  let volume := 2^(2*n)*q^2
  have family := taggedRows_valid (rows := fun s : B => localRows s.1 s.2)
    (fun s r => ⟨(valid s.1 s.2 r).1,(valid s.1 s.2 r).2.1⟩)
    (fun s => distinct s.1 s.2)
  have mass : (∑ i, (rows i).length) = n^2*volume := by
    rw [Fintype.sum_sigma,Fintype.sum_prod_type]
    have each (i j : Fin n) : (∑ r : I (i,j), (rows ⟨(i,j),r⟩).length) = volume := by
      calc
        _ = ∑ _r : I (i,j), profileWidth i := sum_congr rfl fun r _ => by
          simpa only [rows,taggedRows,List.length_map] using (valid i j r).2.2
        _ = Fintype.card (I (i,j))*profileWidth i := by simp
        _ = volume := (profile_budget (q := q) i j).1
    simp only [each, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    rfl
  have sizeBound : n^2*volume ≤ 2^(12*n) := by
    have qSmall : q ≤ 2^(3*n+1) := by rw [pow_succ, Nat.mul_comm]; exact qBound
    calc
      _ ≤ (2^n)^2*(2^(2*n)*(2^(3*n+1))^2) := by
        dsimp [volume]
        gcongr
        exact Nat.lt_two_pow_self.le
      _ = 2^(10*n+2) := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have logBound : 1+Nat.log 2 (∑ i, (rows i).length) ≤ 13*n := by
    rw [mass]
    have h := Nat.log_mono_right (b := 2) sizeBound
    rw [Nat.log_pow (by decide)] at h
    omega
  have rowBudget : Fintype.card (Sigma I) ≤ ∑ i, (rows i).length := by
    calc
      _ = ∑ _ : Sigma I, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun r _ => List.length_pos_iff.mpr (family.1 r).1
  have sumDegrees : ∑ v, (occurrences (fun r => (rows r).toFinset) v).card = ∑ i, (rows i).length := by
    rw [sum_occurrences]
    exact sum_congr rfl fun r _ => List.toFinset_card_of_nodup (family.1 r).2
  have vertexBudget : Fintype.card (Sigma V) ≤ ∑ i, (rows i).length := by
    calc
      _ = ∑ _ : Sigma V, (1:ℕ) := by simp
      _ ≤ ∑ v, (occurrences (fun r => (rows r).toFinset) v).card := by
        apply sum_le_sum
        rintro ⟨⟨i,j⟩,v⟩ _
        rw [taggedRows_occurrences (rows := fun s : B => localRows s.1 s.2), degree i j v]
        exact Nat.one_le_two_pow
      _ = _ := sumDegrees
  refine ⟨Sigma I,Sigma V,inferInstance,inferInstance,inferInstance,rows,family.2,family.1,
    ?_,?_,rowBudget,vertexBudget,?_,?_⟩
  · exact taggedRows_full_free (rows := fun s : B => localRows s.1 s.2)
      (fun s r => (valid s.1 s.2 r).2.1) (fun s => free s.1 s.2)
  · rw [mass]
    have nPos : 1 ≤ n^2 := Nat.pow_pos levels
    have qPos : 1 ≤ q^2 := Nat.pow_pos prime.pos
    calc
      _ ≤ 2^(2*n)*q^2 := Nat.le_mul_of_pos_right _ qPos
      _ ≤ n^2*volume := Nat.le_mul_of_pos_left _ nPos
  · let top : Fin n := ⟨n-1,by omega⟩
    let vertexCount := Fintype.card (Sigma V)
    let rowCount := Fintype.card (Sigma I)
    let M := ∑ i, (rows i).length
    have topMax (i : Fin n) : i.val ≤ top.val := by
      change i.val ≤ n-1
      have := i.isLt
      omega
    have maxLength : M ≤ 2^(top.val+1)*rowCount := calc
      M ≤ ∑ _ : Sigma I, 2^(top.val+1) := by
        apply Finset.sum_le_sum
        rintro ⟨⟨i,j⟩,r⟩ _
        simpa only [rows,taggedRows,List.length_map,(valid i j r).2.2,profileWidth] using
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.add_le_add_right (topMax i) 1)
      _ = _ := by simp [rowCount,Nat.mul_comm]
    have maxDegree : M ≤ 2^top.val*vertexCount := calc
      M = ∑ v, (occurrences (fun r => (rows r).toFinset) v).card := sumDegrees.symm
      _ ≤ ∑ _ : Sigma V, 2^top.val := by
        apply Finset.sum_le_sum
        rintro ⟨⟨i,j⟩,v⟩ _
        rw [taggedRows_occurrences (rows := fun s : B => localRows s.1 s.2), degree i j v]
        exact Nat.pow_le_pow_right (by decide) (topMax j)
      _ = _ := by simp [vertexCount,Nat.mul_comm]
    have select {N shift : ℕ} (sparse : N≤M) (shiftSmall : shift≤1)
        (large : M≤2^(top.val+shift)*N) :
        ∃ i : Fin n, M≤2^(i.val+shift)*N ∧ 2^(i.val+shift)*N≤2*M := by
      have any : ∃ j : ℕ, j<n ∧ M≤2^(j+shift)*N := ⟨top.val,top.isLt,large⟩
      let j := Nat.find any
      obtain ⟨small,fit⟩ := Nat.find_spec any
      refine ⟨⟨j,small⟩,fit,?_⟩
      change 2^(j+shift)*N≤2*M
      by_cases zero : j=0
      · rw [zero,Nat.zero_add]
        exact (Nat.mul_le_mul_right _ (show 2^shift≤2^1 from Nat.pow_le_pow_right (by decide) shiftSmall)).trans
          (Nat.mul_le_mul_left 2 sparse)
      · have previous : j-1<j := by omega
        have rejected := Nat.find_min any previous
        have tooSmall : 2^(j-1+shift)*N<M := lt_of_not_ge fun fitBefore =>
          rejected ⟨previous.trans small,fitBefore⟩
        rw [show j+shift=j-1+shift+1 by omega,pow_succ]
        exact (show (2^(j-1+shift)*2)*N=2*(2^(j-1+shift)*N) by ring).le.trans
          (Nat.mul_le_mul_left _ tooSmall.le)
    obtain ⟨i,rowsMean,rowsUpper⟩ := select (N := rowCount) rowBudget (by decide : 1≤1) maxLength
    obtain ⟨j,verticesMean,verticesUpper⟩ := select (N := vertexCount) vertexBudget (by decide : 0≤1)
      (by simpa only [Nat.add_zero] using maxDegree)
    let w := profileWidth i
    let d := profileDegree j
    change M≤w*rowCount at rowsMean
    change w*rowCount≤2*M at rowsUpper
    simp only [Nat.add_zero] at verticesMean verticesUpper
    change M≤d*vertexCount at verticesMean
    change d*vertexCount≤2*M at verticesUpper
    have long : 2 ≤ w := by
      change 2 ≤ 2^(i.val+1)
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_left 1 (Fin.val i))
    have dc : 0 < d := by change 0 < 2^j.val; positivity
    have fitsMod : w*d^2 < q := by
      apply lt_of_le_of_lt _ room
      change 2^(i.val+1)*(2^j.val)^2 ≤ 2^(3*n)
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := i.isLt; have := j.isLt; omega)
    obtain ⟨block,blockDistinct,blockValid,blockFree,blockMass,blockDegree,_⟩ :=
      prime_quadratic_moment_rows_all_free q long dc fitsMod
    let K := ∑ i, (block i).length
    change K = w*(d*q^2) at blockMass
    have volumeCopies : volume=profileCopies i j*K := by
      have each := (profile_budget (q := q) i j).1
      have number : Fintype.card (I (i,j)) = profileCopies i j*(d*q^2) := by
        change Fintype.card (ProfileIndex q i j) = _
        rw [Fintype.card_sigma]
        simp [d]
      rw [number] at each
      change profileCopies i j*(d*q^2)*w = volume at each
      rw [← each,blockMass]
      ring
    let t := n^2*profileCopies i j
    have repeatMass : M=t*K := calc
      M = n^2*volume := mass
      _ = t*K := by rw [volumeCopies]; dsimp [t]; ring
    have wpos : 0 < w := by omega
    have q2 : 0<q^2 := Nat.pow_pos prime.pos
    have kpos : 0<K := by rw [blockMass]; exact Nat.mul_pos wpos (Nat.mul_pos dc q2)
    have vertexFit : t*(w*q^2) ≤ vertexCount := by
      apply Nat.le_of_mul_le_mul_left (c := K) _ kpos
      calc
        K*(t*(w*q^2)) = M*(w*q^2) := by rw [repeatMass]; ring
        _ ≤ (d*vertexCount)*(w*q^2) := Nat.mul_le_mul_right _ verticesMean
        _ = K*vertexCount := by rw [blockMass]; ring
    have rowFit : t*(d*q^2) ≤ rowCount := by
      apply Nat.le_of_mul_le_mul_left (c := K) _ kpos
      calc
        K*(t*(d*q^2)) = M*(d*q^2) := by rw [repeatMass]; ring
        _ ≤ (w*rowCount)*(d*q^2) := Nat.mul_le_mul_right _ rowsMean
        _ = K*rowCount := by rw [blockMass]; ring
    have ht : 0<t := Nat.mul_pos (Nat.pow_pos levels) (by unfold profileCopies; positivity)
    have legal : BridgeFree (SourceAudit.BeforeIn block) vertexCount := fun k _ => blockFree k
    let clean := disjointRectangularPathCopies block t
    obtain ⟨cleanDistinct,cleanValid,cleanLegal,lengths,degrees⟩ :=
      disjointRectangularPathCopies_regular block blockDistinct (fun i => ⟨(blockValid i).1,(blockValid i).2.1⟩)
        legal (fun i => (blockValid i).2.2) blockDegree t
    have kept : (∑ k, (clean k).length)=M := by
      rw [repeatMass,blockMass]
      simp [clean,lengths,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    have all : ∀ k, IsEmpty (Bridge (SourceAudit.BeforeIn clean) k) :=
      bridgeFree_all_of_cutoff_ge_min cleanLegal ((min_le_left _ _).trans vertexFit)
    have frozenBound {N x : ℕ} (pos : 0<N) (floor : M≤x*N) (cap : x*N≤2*M) :
        (M:ℝ)/(4*(N:ℝ))≤x ∧ (x:ℝ)≤4*(M:ℝ)/N := by
      have posR : (0:ℝ)<N := by exact_mod_cast pos
      have lower : (M:ℝ)≤(x:ℝ)*N := by exact_mod_cast floor
      have upper : (x:ℝ)*N≤2*(M:ℝ) := by exact_mod_cast cap
      exact ⟨(div_le_iff₀ (by positivity)).2 (by nlinarith), (le_div_iff₀ posR).2 (by nlinarith)⟩
    have outCaps := outputAverageCaps_of_uniform clean (fun i => (cleanValid i).2) degrees lengths
    have frozenCaps : frozenListCaps vertexCount rowCount M clean := by
      exact ⟨fun v => by
        rw [degrees v]
        exact frozenBound ((Nat.mul_pos ht (Nat.mul_pos wpos q2)).trans_le vertexFit) verticesMean verticesUpper,
        fun r => by
          rw [lengths r]
          exact frozenBound ((Nat.mul_pos ht (Nat.mul_pos dc q2)).trans_le rowFit) rowsMean rowsUpper⟩
    exact ⟨_,vertexFit,_,rowFit,clean,cleanDistinct,cleanValid,all,kept,outCaps,frozenCaps⟩
  · intro kept sub factor meanL meanD factorNonneg meanLNonneg meanDNonneg capsL capsD
    have pullback (i j : Fin n) (r : ProfileIndex q i j) :
        ∃ l : List (ProfileVertex q i j), l.Sublist (localRows i j r) ∧
          kept (Sigma.mk (i,j) r) = l.map (Sigma.mk (i,j)) :=
      List.sublist_map_iff.mp (sub (Sigma.mk (i,j) r))
    choose chosen chosenSub chosenMap using pullback
    have keepEq (r : Sigma I) : kept r = taggedRows (fun s : B => chosen s.1 s.2) r := by
      rcases r with ⟨⟨i,j⟩,r⟩
      exact chosenMap i j r
    have sumEq : (∑ r, ((kept r).length:ℝ)) = ∑ i, ∑ j, ∑ r, ((chosen i j r).length:ℝ) := by
      rw [Fintype.sum_sigma,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro r _
      rw [chosenMap,List.length_map]
    have keptBound : (∑ r, ((kept r).length:ℝ)) ≤ 16*(volume:ℝ)*factor^2 := by
      rw [sumEq]
      apply dyadic_block_sublist_mass_bound localRows chosen (fun i j r => (valid i j r).2.1)
        chosenSub (fun i j r => (valid i j r).2.2.le) (fun i j v => (degree i j v).le)
        (volume:ℝ) (by positivity)
      · intro i j
        exact_mod_cast (profile_budget (q := q) i j).1.le
      · intro i j
        exact_mod_cast (profile_budget (q := q) i j).2.le
      · exact factorNonneg
      · exact meanLNonneg
      · exact meanDNonneg
      · intro i j r active
        have cap := capsL (Sigma.mk (i,j) r) (by simpa [chosenMap] using active)
        simpa only [chosenMap,List.length_map] using cap
      · intro i j v active
        have deg : (occurrences (fun r => (kept r).toFinset) (Sigma.mk (i,j) v)).card =
            (occurrences (fun r => (chosen i j r).toFinset) v).card := by
          simp only [keepEq]
          exact taggedRows_occurrences (rows := fun s : B => chosen s.1 s.2) (i,j) v
        have globalActive : 0 < (occurrences (fun r => (kept r).toFinset) (Sigma.mk (i,j) v)).card := by
          rw [deg]
          exact active
        simpa only [deg] using capsD (Sigma.mk (i,j) v) globalActive
    have logReal : 1+(Nat.log 2 (∑ i, (rows i).length):ℝ) ≤ 13*(n:ℝ) := by exact_mod_cast logBound
    calc
      _ ≤ (16*(volume:ℝ)*factor^2)*(13*(n:ℝ))^2 := by gcongr
      _ = 2704*factor^2*((n:ℝ)^2*volume) := by ring
      _ = _ := by rw [mass]; push_cast; rfl

/-- The subsequence bound for the dyadic full-free family. -/
theorem exists_full_free_dyadic_sublist_obstruction (n : ℕ) (levels : 0 < n) :
    ∃ (I V : Type) (finiteI : Fintype I) (finiteV : Fintype V) (eqV : DecidableEq V),
      letI := finiteI
      letI := finiteV
      letI := eqV
      ∃ rows : I → List V,
        Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
        (∀ d, IsEmpty (Bridge (SourceAudit.BeforeIn rows) d)) ∧
        let M := ∑ i, (rows i).length
        2^(2*n) ≤ M ∧ Fintype.card I ≤ M ∧ Fintype.card V ≤ M ∧
        ∀ (kept : I → List V), (∀ i, (kept i).Sublist (rows i)) →
          ∀ (factor meanL meanD : ℝ), 0 ≤ factor → 0 ≤ meanL → 0 ≤ meanD →
          (∀ r, kept r ≠ [] →
            meanL ≤ factor*(kept r).length ∧ ((kept r).length:ℝ) ≤ factor*meanL) →
          (∀ v, 0 < (occurrences (fun r => (kept r).toFinset) v).card →
            meanD ≤ factor*(occurrences (fun r => (kept r).toFinset) v).card ∧
            ((occurrences (fun r => (kept r).toFinset) v).card:ℝ) ≤ factor*meanD) →
          (∑ i, ((kept i).length:ℝ))*(1+(Nat.log 2 M:ℝ))^2 ≤ 2704*factor^2*M := by
  obtain ⟨I,V,finiteI,finiteV,eqV,rows,distinct,valid,free,minimum,rowsFit,verticesFit,_,obstruct⟩ :=
    exists_full_free_dyadic_sublist_obstruction_and_repacking n levels
  exact ⟨I,V,finiteI,finiteV,eqV,rows,distinct,valid,free,minimum,rowsFit,verticesFit,obstruct⟩

end OnlineReachabilityPreservers
