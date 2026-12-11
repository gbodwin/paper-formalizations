import OnlineReachabilityPreservers.RepeatedRegularPaths
import Mathlib.Data.List.FinRange

/-! Regular path families with independent width and degree from directed coordinate fibers. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private abbrev FiberVertex (w d : ℕ) := Fin d → Fin w

private abbrev FiberLabel {w d : ℕ} (zero : Fin w) :=
  Σ a : Fin d, {base : FiberVertex w d // base a = zero}

private def fiberPoint {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero)
    (x : Fin w) : FiberVertex w d :=
  Function.update r.2.val r.1 x

private def fiberPath {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero) : List (FiberVertex w d) :=
  List.ofFn (fiberPoint r)

private theorem fiberPoint_axis {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero) (x : Fin w) :
    fiberPoint r x r.1 = x := by simp [fiberPoint]

private theorem fiberPoint_injective {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero) :
    Function.Injective (fiberPoint r) := by
  intro x y equal
  simpa only [fiberPoint_axis] using congrFun equal r.1

private theorem fiberPath_nodup {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero) :
    (fiberPath r).Nodup :=
  List.nodup_ofFn_ofInjective (fiberPoint_injective r)

private theorem fiberPath_mem_iff {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero)
    (v : FiberVertex w d) :
    v ∈ fiberPath r ↔ ∀ a ≠ r.1, v a = r.2.val a := by
  constructor
  · intro on
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp on
    intro a off
    exact Function.update_of_ne off _ _
  · intro fixed
    apply List.mem_ofFn.mpr
    refine ⟨v r.1, funext fun a => ?_⟩
    by_cases same : a = r.1
    · subst a
      exact fiberPoint_axis r _
    · exact (Function.update_of_ne same _ _).trans (fixed a same).symm

private theorem fiberPath_idx {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero)
    (x : Fin w) : (fiberPath r).idxOf (fiberPoint r x) = x.val := by
  have bound : x.val < (fiberPath r).length := by simp [fiberPath]
  simpa [fiberPath] using (fiberPath_nodup r).idxOf_getElem (i := x.val) bound

private theorem fiberPath_before_iff {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero)
    (u v : FiberVertex w d) :
    Before fiberPath r u v ↔ u ∈ fiberPath r ∧ v ∈ fiberPath r ∧ u r.1 < v r.1 := by
  unfold SourceAudit.BeforeIn
  constructor <;> rintro ⟨onU, onV, order⟩
  · refine ⟨onU, onV, ?_⟩
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp onU
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp onV
    simpa only [fiberPath_idx, fiberPoint_axis, Fin.lt_def] using order
  · refine ⟨onU, onV, ?_⟩
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp onU
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp onV
    simpa only [fiberPath_idx, fiberPoint_axis, Fin.lt_def] using order

private def fiberThrough {w d : ℕ} (zero : Fin w) (v : FiberVertex w d) (a : Fin d) :
    FiberLabel (d := d) zero :=
  ⟨a, ⟨Function.update v a zero, Function.update_self a zero v⟩⟩

private theorem fiberThrough_injective {w d : ℕ} (zero : Fin w) (v : FiberVertex w d) :
    Function.Injective (fiberThrough zero v) :=
  fun _ _ equal => congrArg Sigma.fst equal

private theorem fiberPath_through {w d : ℕ} (zero : Fin w) (v : FiberVertex w d) (a : Fin d) :
    v ∈ fiberPath (fiberThrough zero v a) := by
  apply (fiberPath_mem_iff _ _).2
  intro b off
  exact (Function.update_of_ne off _ _).symm

private theorem fiberThrough_eq {w d : ℕ} {zero : Fin w} (r : FiberLabel (d := d) zero)
    (v : FiberVertex w d) (on : v ∈ fiberPath r) :
    fiberThrough zero v r.1 = r := by
  obtain ⟨a, base⟩ := r
  apply congrArg (Sigma.mk a)
  apply Subtype.ext
  funext b
  change Function.update v a zero b = base.val b
  by_cases same : b = a
  · subst b
    rw [Function.update_self, base.property]
  · exact (Function.update_of_ne same _ _).trans ((fiberPath_mem_iff _ _).1 on b same)

private theorem fiberPath_step_mono {w d : ℕ} {zero : Fin w} {r : FiberLabel (d := d) zero}
    {u v : FiberVertex w d} (step : Before fiberPath r u v) (a : Fin d) : u a ≤ v a := by
  obtain ⟨onU, onV, strict⟩ := (fiberPath_before_iff r u v).1 step
  by_cases same : a = r.1
  · simpa only [same] using strict.le
  · exact (((fiberPath_mem_iff r u).1 onU a same).trans
        ((fiberPath_mem_iff r v).1 onV a same).symm).le

private theorem fiberPath_bridgeFree {w d : ℕ} (zero : Fin w) (cutoff : ℕ) :
    BridgeFree (Before (@fiberPath w d zero)) cutoff := by
  intro k _
  constructor
  intro b
  have mono (a : Fin d) : Monotone (fun i => b.vertex i a) :=
    Fin.monotone_iff_le_succ.mpr fun i => fiberPath_step_mono (b.arcStep i) a
  obtain ⟨riverStart, riverEnd, _⟩ := (fiberPath_before_iff _ _ _).1 b.riverStep
  have fixed (a : Fin d) (off : a ≠ b.river.1) (i : Fin (k+2)) :
      b.vertex i a = b.vertex 0 a := by
    have first := (fiberPath_mem_iff _ _).1 riverStart a off
    have last := (fiberPath_mem_iff _ _).1 riverEnd a off
    exact le_antisymm ((mono a (Fin.le_last i)).trans_eq (last.trans first.symm))
      (mono a (Fin.zero_le i))
  let i : Fin (k+1) := 0
  obtain ⟨arcStart, _, strict⟩ := (fiberPath_before_iff _ _ _).1 (b.arcStep i)
  have axis : (b.arc i).1 = b.river.1 := by
    by_contra off
    exact strict.ne ((fixed _ off i.castSucc).trans (fixed _ off i.succ).symm)
  have arcPoint : b.vertex 0 ∈ fiberPath (b.arc i) := by simpa [i] using arcStart
  apply b.river_ne_arc i
  calc
    b.river = fiberThrough zero (b.vertex 0) b.river.1 :=
      (fiberThrough_eq b.river _ riverStart).symm
    _ = fiberThrough zero (b.vertex 0) (b.arc i).1 := by rw [axis]
    _ = b.arc i := fiberThrough_eq _ _ arcPoint


private theorem fiberPath_injective {w d : ℕ} (zero : Fin w) (wide : 2 ≤ w) :
    Function.Injective (@fiberPath w d zero) := by
  intro r s same
  let x : Fin w := ⟨0, by omega⟩
  let y : Fin w := ⟨1, by omega⟩
  have first : fiberPoint r x ∈ fiberPath r := List.mem_ofFn.mpr ⟨x, rfl⟩
  have second : fiberPoint r y ∈ fiberPath r := List.mem_ofFn.mpr ⟨y, rfl⟩
  have axis : r.1 = s.1 := by
    by_contra off
    have left := (fiberPath_mem_iff s _).1 (same ▸ first) r.1 off
    have right := (fiberPath_mem_iff s _).1 (same ▸ second) r.1 off
    have impossible := left.trans right.symm
    simp [fiberPoint_axis, x, y] at impossible
  calc
    r = fiberThrough zero (fiberPoint r x) r.1 := (fiberThrough_eq r _ first).symm
    _ = fiberThrough zero (fiberPoint r x) s.1 := by rw [axis]
    _ = s := fiberThrough_eq s _ (same ▸ first)

private theorem fiberPath_degree {w d : ℕ} (zero : Fin w) (v : FiberVertex w d) :
    (occurrences (fun r : FiberLabel zero => (fiberPath r).toFinset) v).card = d := by
  classical
  have incident : occurrences (fun r : FiberLabel zero => (fiberPath r).toFinset) v =
      univ.image (fiberThrough zero v) := by
    ext r
    simp only [mem_occurrences, List.mem_toFinset, mem_image, mem_univ, true_and]
    exact ⟨fun on => ⟨r.1, fiberThrough_eq r v on⟩,
      fun ⟨a, equal⟩ => equal ▸ fiberPath_through zero v a⟩
  rw [incident, card_image_of_injective _ (fiberThrough_injective zero v)]
  simp

/-- Direct each coordinate fiber of [w]^d in increasing order. Each vertex lies on one
fiber per axis. Any bridge chain would be confined to the river's coordinate fiber. -/
theorem exists_regular_coordinate_fiber_paths (width degree cutoff : ℕ)
    (wide : 2 ≤ width) (positive : 0 < degree) :
    ∃ paths : Fin (degree * width^(degree-1)) → List (Fin (width^degree)),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) cutoff ∧ (∀ i, (paths i).length = width) ∧
      ∀ v, (occurrences (fun i => (paths i).toFinset) v).card = degree := by
  classical
  let zero : Fin width := ⟨0, by omega⟩
  let P := FiberVertex width degree
  let R := FiberLabel (d := degree) zero
  have cardP : Fintype.card P = width^degree := by simp [P]
  have length (r : R) : (fiberPath r).length = width := by simp [fiberPath]
  have counted : degree * width^degree = width * Fintype.card R := by
    calc
      degree * width^degree = ∑ _ : P, degree := by simp [cardP, Nat.mul_comm]
      _ = ∑ v : P, (occurrences (fun r : R => (fiberPath r).toFinset) v).card :=
        sum_congr rfl fun v _ => (fiberPath_degree zero v).symm
      _ = ∑ r : R, (fiberPath r).toFinset.card := sum_occurrences _
      _ = ∑ _ : R, width := sum_congr rfl fun r _ =>
        (List.toFinset_card_of_nodup (fiberPath_nodup r)).trans (length r)
      _ = width * Fintype.card R := by simp [Nat.mul_comm]
  have pow : width^degree = width^(degree-1)*width :=
    (congrArg (width^·) (show degree = degree-1+1 by omega)).trans (Nat.pow_succ _ _)
  have cardR : Fintype.card R = degree * width^(degree-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < width by omega)
    rw [← counted, pow]
    ring
  let point : P ≃ Fin (width^degree) := (Fintype.equivFin P).trans (finCongr cardP)
  let row : R ≃ Fin (degree * width^(degree-1)) := (Fintype.equivFin R).trans (finCongr cardR)
  let paths (i : Fin (degree * width^(degree-1))) := (fiberPath (row.symm i)).map point
  have rev (i : Fin (degree * width^(degree-1))) :
      (paths i).map point.symm = fiberPath (row.symm i) := by
    simp [paths, List.map_map, Function.comp_def]
  have distinct : Function.Injective paths := by
    intro i j equal
    apply row.symm.injective
    apply fiberPath_injective zero wide
    exact (rev i).symm.trans ((congrArg (List.map point.symm) equal).trans (rev j))
  have simple (i : Fin (degree * width^(degree-1))) : (paths i).Nodup :=
    (fiberPath_nodup (row.symm i)).map point.injective
  have pathLength (i : Fin (degree * width^(degree-1))) : (paths i).length = width := by
    simp [paths, length]
  refine ⟨paths, distinct, fun i => ⟨List.length_pos_iff.mp (by rw [pathLength]; omega), simple i⟩,
    ?_, pathLength, ?_⟩
  · intro k bound
    constructor
    intro b
    have back (i : Fin (degree * width^(degree-1))) (u v : Fin (width^degree))
        (step : Before paths i u v) : Before (fun j => fiberPath (row.symm j)) i (point.symm u) (point.symm v) := by
      simpa only [SourceAudit.BeforeIn, rev] using listBefore_map point.symm
        (rev i ▸ fiberPath_nodup (row.symm i)) step
    let undo : Bridge (Before (@fiberPath width degree zero)) k := (b.mapVertices point.symm point.symm.injective back).mapPaths
      row.symm row.symm.injective (fun _ _ _ step => step)
    exact ((fiberPath_bridgeFree zero cutoff) bound).false undo
  · intro v
    have sameCard := fiberPath_degree zero (point.symm v)
    refine Eq.trans ?_ sameCard
    apply card_bij (fun i _ => row.symm i)
    · intro i hi
      simpa only [mem_occurrences, List.mem_toFinset, ← rev i, List.mem_map, Equiv.symm_apply_eq, Equiv.apply_symm_apply,
        exists_eq_right] using hi
    · intro i _ j _ eq
      exact row.symm.injective eq
    · intro r hr
      refine ⟨row r, ?_, row.symm_apply_apply r⟩
      simpa only [mem_occurrences, List.mem_toFinset, paths, List.mem_map,
        Equiv.symm_apply_apply, ← Equiv.eq_symm_apply, exists_eq_right] using hr

/-- A coordinate grid with compatible width and degree can be repeated within both
original budgets while retaining at least one eighth of the mass and all four caps. -/
theorem frozen_of_compatible_coordinate_fiber_paths {n p M degree width cutoff : ℕ}
    (wide : 2 ≤ width) (positive : 0 < degree)
    (nFit : width^degree ≤ n) (pFit : degree * width^(degree-1) ≤ p)
    (mFit : degree * width^degree ≤ M)
    (lowerV : M ≤ 4*degree*n) (lowerI : M ≤ 4*width*p)
    (upperV : degree*n ≤ 4*M) (upperI : width*p ≤ 4*M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) cutoff ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨paths, distinct, valid, free, length, regular⟩ :=
    exists_regular_coordinate_fiber_paths width degree cutoff wide positive
  have widthPos : 0 < width := by omega
  have mass : width * (degree * width^(degree-1)) = degree * width^degree := by
    have pow : width^degree = width^(degree-1)*width :=
      (congrArg (width^·) (show degree = degree-1+1 by omega)).trans (Nat.pow_succ _ _)
    rw [pow]
    ring
  exact frozen_of_compatible_regular_path_block paths distinct valid free length regular
    (Nat.pow_pos widthPos) (Nat.mul_pos positive (Nat.pow_pos widthPos)) widthPos
    nFit pFit (mass ▸ mFit) lowerV lowerI upperV upperI


/-- At positive supported budgets, the coordinate grid can use the least compatible
degree and the least compatible width of at least two. Its exact size is the only
additional fit requirement. -/
theorem frozen_of_coordinate_fiber_fit {n p M cutoff : ℕ}
    (nPos : 0 < n) (pPos : 0 < p) (nMass : n ≤ M) (pMass : p ≤ M)
    (nFit : (max 2 ((M-1)/(4*p)+1))^((M-1)/(4*n)+1) ≤ n)
    (pFit : ((M-1)/(4*n)+1) * (max 2 ((M-1)/(4*p)+1))^((M-1)/(4*n)) ≤ p)
    (mFit : ((M-1)/(4*n)+1) * (max 2 ((M-1)/(4*p)+1))^((M-1)/(4*n)+1) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) cutoff ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let ceil (b : ℕ) := (M-1)/(4*b)+1
  have cap {b : ℕ} (bPos : 0 < b) (bMass : b ≤ M) :
      M ≤ 4 * ceil b * b ∧ ceil b * b ≤ 2 * M := by
    have strict := Nat.lt_mul_div_succ (M-1) (show 0 < 4*b by omega)
    have floor := Nat.div_mul_le_self (M-1) (4*b)
    constructor
    · have enough : M ≤ (4*b)*ceil b := by dsimp [ceil]; omega
      calc
        M ≤ (4*b)*ceil b := enough
        _ = 4*ceil b*b := by ring
    · have spent : 4*(ceil b*b) ≤ (M-1)+4*b := by
        calc
          4*(ceil b*b) = ((M-1)/(4*b))*(4*b) + 4*b := by dsimp [ceil]; ring
          _ ≤ (M-1)+4*b := Nat.add_le_add_right floor _
      omega
  have nCap := cap nPos nMass
  have pCap := cap pPos pMass
  have widthUpper : max 2 (ceil p) * p ≤ 4*M := by
    rcases le_total 2 (ceil p) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  have pFit' : ceil n * (max 2 (ceil p))^(ceil n-1) ≤ p := by simpa [ceil] using pFit
  exact frozen_of_compatible_coordinate_fiber_paths (width := max 2 (ceil p)) (degree := ceil n)
    (le_max_left _ _) (Nat.succ_pos _) nFit pFit' mFit nCap.1
    (pCap.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _))))
    (nCap.2.trans (by omega)) widthUpper


/-- Bounded means admit a numerical budget threshold independent of the bridge cutoff.
Unlike the construction from high incidence girth, this proof only uses monotone
movement through the coordinate fibers. -/
theorem frozen_of_bounded_means_coordinate_fibers {n p M C cutoff : ℕ}
    (nMass : n ≤ M) (pMass : p ≤ M) (nMean : M ≤ C*n) (pMean : M ≤ C*p)
    (threshold : let g := max 2 ((C+3)/4); g^(g+1) ≤ min n p) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) cutoff ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let g := max 2 ((C+3)/4)
  have wide : 2 ≤ g := le_max_left _ _
  have gPos : 0 < g := by omega
  have nLarge : g^(g+1) ≤ n := threshold.trans (min_le_left _ _)
  have pLarge : g^(g+1) ≤ p := threshold.trans (min_le_right _ _)
  have nPos : 0 < n := (Nat.pow_pos gPos).trans_le nLarge
  have pPos : 0 < p := (Nat.pow_pos gPos).trans_le pLarge
  have ceilBound {b : ℕ} (bPos : 0 < b) (bound : M ≤ C*b) : (M-1)/(4*b)+1 ≤ g := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (show 0 < 4*b by omega)).2
    have four : C ≤ 4*g :=
      (show C ≤ 4*((C+3)/4) by omega).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
    have cap : M ≤ g*(4*b) := bound.trans ((Nat.mul_le_mul_right _ four).trans_eq (by ring))
    omega
  let d := (M-1)/(4*n)+1
  let w := max 2 ((M-1)/(4*p)+1)
  have db : d ≤ g := ceilBound nPos nMean
  have wb : w ≤ g := max_le wide (ceilBound pPos pMean)
  have vertexBound : w^d ≤ g^g :=
    (Nat.pow_le_pow_left wb _).trans (Nat.pow_le_pow_right gPos db)
  have massBound : d*w^d ≤ g^(g+1) :=
    (Nat.mul_le_mul db vertexBound).trans_eq (by rw [Nat.pow_succ, Nat.mul_comm])
  have pathBound : d*w^(d-1) ≤ g^(g+1) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < w from
      (by decide : 0 < 2).trans_le (le_max_left _ _)) (Nat.sub_le _ _))).trans massBound
  exact frozen_of_coordinate_fiber_fit nPos pPos nMass pMass
    (vertexBound.trans ((Nat.pow_le_pow_right gPos (by omega)).trans nLarge))
    (pathBound.trans pLarge) (massBound.trans (nLarge.trans nMass))

end OnlineReachabilityPreservers
