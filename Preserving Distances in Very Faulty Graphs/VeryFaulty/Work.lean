import VeryFaulty.Probability

/-!
A finite work model for Lemma 2.2. The units are adjacency-list entry
inspections, vertex visits and sampled labels, not CPU instructions.
The forward equations for the scan, reverse marking and last-edge readout
are BFS.start, next, propagate and read_near.
-/
namespace VeryFaulty.Source
open Finset BFS
variable {V : Type} [Fintype V] [DecidableEq V] {R Q : Rel V}

noncomputable def arcsCount (R : Rel V) := ∑ y, (preds R y).card
noncomputable def scan (R : Rel V) (t : V) :=
  ∑ i ∈ range (Fintype.card V), ∑ y ∈ layer R t i, ((preds R y).card + 2)

theorem scan_le (R : Rel V) (t : V) : scan R t ≤ arcsCount R + 2*Fintype.card V := by
  have dis : (↑(range (Fintype.card V)) : Set ℕ).PairwiseDisjoint (layer R t) := by
    intro i _ j _ h
    exact disjoint_left.mpr (fun _ hi hj => h (unique hi hj))
  unfold scan
  rw [← sum_biUnion dis]
  apply (sum_le_sum_of_subset (subset_univ _)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm _ 2]
  exact le_rfl

omit [DecidableEq V] in
theorem arcs_mono (h : ∀ ⦃x y⦄, Q x y → R x y) : arcsCount Q ≤ arcsCount R :=
  sum_le_sum fun _ _ => card_le_card (fun _ hm => in_preds.mpr (h (in_preds.mp hm)))

/-- The scan visits each reached vertex twice, once in each direction,
and inspects incoming neighbors once. Per round we allow one entire
arc scan for pruning and three vertex passes for marking/readout.
Sampling uses at most n list entries after saturation. -/
noncomputable def pass (R : Rel V) (t : V) :=
  scan R t + arcsCount R + 3*Fintype.card V

noncomputable def measured (t : V) (L k : ℕ) :
    (f : ℕ) → Rel V → Finset V → (tape V L k f).Ω → Finset V × ℕ
  | 0,R,S,_ => (Near R t 1 (support R S t),pass R t)
  | f+1,R,S,z =>
    let T := support R S t
    let E := Near R t 1 T
    let U := Near R t (threshold L f) T ∪ capped z.1
    let p := (Fintype.card V / threshold L f + 1)*k
    let a := measured t L k f (prune R t T E) U z.2
    (E ∪ a.1,pass R t + min p (Fintype.card V) + a.2)

theorem measured_spec (R : Rel V) (sym : Bool) (S : Finset V) (t : V) (L k f : ℕ)
    (z : (tape V L k f).Ω) :
    (measured t L k f R S z).1 = runTarget sym t L k f R S z ∧
    (measured t L k f R S z).2 ≤ (f+1)*(2*arcsCount R + 6*Fintype.card V) := by
  induction f generalizing R S with
  | zero =>
    rw [measured,runTarget]
    have := scan_le R t
    simp only [pass,zero_add,one_mul]
    exact ⟨trivial,by omega⟩
  | succ f ih =>
    let T := support R S t
    let E := Near R t 1 T
    let U := Near R t (threshold L f) T ∪ capped z.1
    let Q := prune R t T E
    let a := measured t L k f Q U z.2
    let p := (Fintype.card V / threshold L f + 1)*k
    have sub : arcsCount Q ≤ arcsCount R := arcs_mono (fun _ _ e => e.1)
    obtain ⟨eq,hc⟩ := ih Q U z.2
    constructor
    · change E ∪ a.1 = E ∪ runTarget sym t L k f Q U z.2
      exact congrArg (E ∪ ·) eq
    change pass R t + min p (Fintype.card V) + a.2 ≤ _
    have cur : pass R t + min p (Fintype.card V) ≤ 2*arcsCount R + 6*Fintype.card V := by
      unfold pass
      have := scan_le R t
      omega
    rw [Nat.succ_mul,add_comm _ (2*arcsCount R + 6*Fintype.card V)]
    exact Nat.add_le_add cur (hc.trans (Nat.mul_le_mul_left _ (by omega)))

/-- A final scan collects the recorded incoming arcs. For L=1 the
algorithm simply retains all original arcs. -/
noncomputable def work (R : Rel V) (S : Finset V) (f L k : ℕ) (z : (tape V L k f).Ω) :=
  if 2 ≤ L then (∑ t, (measured t L k f R S z).2) + arcsCount R + Fintype.card V
  else arcsCount R + Fintype.card V

theorem work_le (R : Rel V) (S : Finset V) (f L k : ℕ) (z : (tape V L k f).Ω)
    (hn : 0 < Fintype.card V) : work R S f L k z ≤
      (f+1)*Fintype.card V*(3*arcsCount R + 7*Fintype.card V) := by
  let n := Fintype.card V
  let m := arcsCount R
  have hb : m+n ≤ (f+1)*n*(m+n) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hn)
  have hsum : (∑ t, (measured t L k f R S z).2) ≤ n*((f+1)*(2*m+6*n)) := by
    apply (sum_le_sum (s := univ) (fun t _ => (measured_spec R false S t L k f z).2)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_rfl
  have top : n*((f+1)*(2*m+6*n)) + (f+1)*n*(m+n) = (f+1)*n*(3*m+7*n) := by ring
  unfold work
  split
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add hsum hb).trans top.le
  exact hb.trans ((Nat.le_add_left _ _).trans top.le)

theorem lemma22_scans (R : Rel V) (S : Finset V) (f L k : ℕ) (z : (tape V L k f).Ω)
    (hf : 1 ≤ f) (hn : 0 < Fintype.card V) (hm : Fintype.card V ≤ 2*arcsCount R) :
    work R S f L k z ≤ 34*f*Fintype.card V*arcsCount R := by
  apply (work_le R S f L k z hn).trans
  calc
    _ ≤ 2*f*Fintype.card V*(17*arcsCount R) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ = _ := by ring

end VeryFaulty.Source
