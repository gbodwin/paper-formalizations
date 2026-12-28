import RestorableShortestPaths.Randomized
import RestorableShortestPaths.CoreConstructorReal

namespace RestorableShortestPaths.Randomized

open Binary

private theorem value_bound (xs : Bits) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    simp only [value,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

private theorem value_injective {p q : Bits} (hl : p.length = q.length)
    (hv : value p = value q) : p=q := by
  induction p generalizing q with
  | nil => simpa using hl.symm
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      simp only [value] at hv
      cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at hv <;>
        first | omega | congr 1; exact ih hl (by omega)

def sampleIndex {b : ℕ} (word : Fin b → Bool) : Fin (2^b) :=
  ⟨value (List.ofFn word), by simpa using value_bound (List.ofFn word)⟩

theorem sample_bijective (b : ℕ) : Function.Bijective (@sampleIndex b) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y h => List.ofFn_injective (value_injective (by simp) (congrArg Fin.val h)),by simp⟩

def powerBits (d : ℕ) : Bits := List.replicate d false ++ [true]

theorem power_value (d : ℕ) : value (powerBits d) = 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    change value (List.replicate (d+1) false ++ [true]) = _
    rw [List.replicate_succ, List.cons_append]
    simp only [value, Bool.toNat_false, Nat.zero_add, pow_succ]
    change 2 * value (powerBits d) = _
    rw [ih, Nat.mul_comm]

/-- One emitted denominator and a row of literal coin flips for each edge.
The row order is the input edge order. -/
def sampleTable {m b : ℕ} (d : ℕ) (coin : Fin m → Fin b → Bool) : Table :=
  ⟨powerBits d, List.ofFn (fun i => List.ofFn (coin i))⟩

theorem table_reads {m b : ℕ} (d : ℕ) (coin : Fin m → Fin b → Bool) :
    (sampleTable d coin).nums.length = m ∧
    ((sampleTable d coin).nums.map List.length).sum = m*b ∧
    (sampleTable d coin).den.length = d+1 := by
  simp [sampleTable, powerBits, List.map_ofFn, Function.comp_def, List.ofFn_const]

/-- The fair-bit tape and uniformly distributed labels are in bijection. -/
theorem bad_tapes_eq {m b : ℕ} (bad : (Fin m → Fin (2^b)) → Prop) [DecidablePred bad]
    [DecidablePred (fun coin : Fin m → Fin b → Bool => bad (fun i => sampleIndex (coin i)))] :
    (Finset.univ.filter (fun coin : Fin m → Fin b → Bool => bad (fun i => sampleIndex (coin i)))).card =
      (Finset.univ.filter bad).card := by
  classical
  let eq := Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.ofBijective _ (sample_bijective b))
  let e := Equiv.subtypeEquiv (p := fun coin => bad (fun i => sampleIndex (coin i)))
    (q := bad) eq (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype] using Fintype.card_congr e

/-- Dyadic table size, including a sign bit and the full explicit binary
denominator in every row, bounded by a constant times f log₂ n for fixed c. -/
theorem row_bits {n m f c : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f) (hm : 2*m ≤ n*(n-1)) :
    1 + drawBits n m f c + (shiftBits n m f c + 1) ≤ (40+4*c)*f*n.log2 := by
  have hlog : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have hcard : m ≤ n*n :=
    (show m ≤ n*(n-1) by omega).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hml : m.log2 ≤ 2*(n.log2+1) := by
    by_cases hz : m=0
    · simp [hz]
    apply Nat.le_of_lt
    apply (Nat.log2_lt hz).mpr
    have lt : n < 2^(n.log2+1) := Nat.lt_log2_self
    calc
      m ≤ n*n := hcard
      _ < (2^(n.log2+1))^2 := by rw [pow_two]; exact Nat.mul_self_lt_mul_self lt
      _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have hc : 2*min f m+4+c ≤ (6+c)*f := by
    have hcf := Nat.mul_le_mul_left (4+c) hf
    have hfm := Nat.min_le_left f m
    nlinarith
  have hd : drawBits n m f c ≤ 1 + ((6+c)*f)*(2*n.log2) :=
    Nat.add_le_add_left (Nat.mul_le_mul hc (by omega)) _
  have hbig := Nat.mul_le_mul hf hlog
  have ht := Nat.mul_le_mul_right n.log2 hf
  unfold shiftBits
  nlinarith

theorem eval_sample {n m b : ℕ} (d : ℕ) (edge : Fin m → Arc (Fin n))
    (coin : Fin m → Fin b → Bool) :
    (sampleTable d coin).eval (List.ofFn edge) = numerator edge (fun i => sampleIndex (coin i)) := by
  funext a
  unfold Table.eval numerator Incidence.delta
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [sampleTable]
  · intro i hi hi'
    simp [sampleTable, List.getElem_zip, rawLabel, sampleIndex]

/-- The Boolean-tape output of the graph sampler, decoded from its actual
binary rows. The common denominator is written once. -/
theorem cor22_sampleTable {n m f c : ℕ} (G : Graph (Fin n)) (edge : Fin m → Arc (Fin n))
    (he : Incidence.Cover G edge) (hn : 2 ≤ n) (hm : 2*m ≤ n*(n-1)) :
    let b := drawBits n m f c
    let d := shiftBits n m f c
    let bad := fun coin : Fin m → Fin b → Bool =>
      let out := sampleTable d coin
      ¬ ATW G f (1 : ℝ) (normalize (value out.den) (out.eval (List.ofFn edge)))
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^b)^m := by
  intro b d bad _
  classical
  let fail := fun a : Fin m → Fin (2^b) =>
    ¬ATW G f (1 : ℝ) (normalize ((2 : ℤ)^d) (numerator edge a))
  have heq : Finset.univ.filter bad =
      Finset.univ.filter (fun coin : Fin m → Fin b → Bool => fail (fun i => sampleIndex (coin i))) := by
    ext coin
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,bad,fail,eval_sample]
    simp [sampleTable,power_value]
  rw [heq, bad_tapes_eq fail]
  exact cor22_fixed_bits c he hn hm

/-- Concrete trial family for the usual finite simple graph edge list. -/
theorem cor22_graph {n f c : ℕ} (H : SimpleGraph (Fin n)) [Fintype H.edgeSet]
    (E : Route (Fin n)) (hE : Presentation (Graph.ofSimpleGraph H) E) (hn : 2 ≤ n) :
    let b := drawBits n E.length f c
    let d := shiftBits n E.length f c
    let failure := fun coin : Fin E.length → Fin b → Bool =>
      let out := sampleTable d coin
      ¬ ATW (Graph.ofSimpleGraph H) f (1 : ℝ) (normalize (value out.den) (out.eval E))
    ∀ [DecidablePred failure], (Finset.univ.filter failure).card * n^c ≤ (2^b)^E.length := by
  intro b d failure _
  classical
  let edge (i : Fin E.length) := E[i]
  have hc : Incidence.Cover (Graph.ofSimpleGraph H) edge := by
    intro s t ha
    obtain ⟨a,hm,he⟩ := hE.cover ha
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i,hi⟩,by simpa [edge,ei] using he⟩
  have hm : 2*E.length ≤ n*(n-1) := by
    have h := H.card_edgeFinset_le_card_choose_two
    rw [← hE.size,Fintype.card_fin,Nat.choose_two_right] at h
    omega
  have heq : List.ofFn edge = E := List.ofFn_getElem
  have h := cor22_sampleTable (f := f) (c := c) (Graph.ofSimpleGraph H) edge hc hn hm
  simpa only [heq] using h

end RestorableShortestPaths.Randomized
