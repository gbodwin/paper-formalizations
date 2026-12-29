import Spanning.FiniteReal

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds
variable {n L k : ℕ} {a : Live (Vertex n)}

abbrev Bank (L : ℕ) := W L → W L

def bank (L : ℕ) (f : ℕ → ℕ) : Bank L := fun i => enc L (f i.val)

structure Sum (L : ℕ) where
  mass : W L
  bucket : Option (W L)

/-- Each iteration loads the next weight, compares once, branches, adds
and advances the loop. The array index and all arithmetic use words. -/
def prefixSum (B : Bank L) (x : W L) : ℕ → CPU.Task (Sum L)
| 0 => ⟨⟨enc L 0,none⟩,1⟩
| k+1 =>
  let v := prefixSum B x k
  let i := enc L k
  let b := if x < v.val.mass then v.val.bucket else some i
  ⟨⟨plus v.val.mass (B i),b⟩,v.steps+7⟩

def out (k : ℕ) (q : CPU.Task (Sum L)) : CPU.Task Header :=
  ⟨⟨q.val.mass.val,q.val.bucket.map Fin.val,k⟩,q.steps⟩

theorem prefix_eq (s : Space n L) (r : Rows a.index n) (x : W L) (le : k ≤ L) :
    let q := prefixSum (bank L (weightsAt a.index)) x k
    q.val.mass.val = (scan (weightsAt a.index) x.val k).mass ∧
    q.val.bucket.map Fin.val = (scan (weightsAt a.index) x.val k).bucket ∧
    q.steps = 7*k+1 := by
  induction k with
  | zero => exact ⟨zero L,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨p,e,c⟩ := ih (by omega)
    have z : Fits L ((scan (weightsAt a.index) x.val (k+1)).mass) := by
      rw [scan_eq]
      exact smaller s.headers ((mass_cap r _).trans (Nat.mul_le_mul_right _ le))
    have idx : (enc L k).val = k := exact_enc (smaller s.total (by omega))
    have val : (bank L (weightsAt a.index) (enc L k)).val = weightsAt a.index k := by
      rw [bank,idx]
      exact exact_enc (smaller z (by rw [scan]; exact Nat.le_add_left ..))
    simp only [prefixSum,scan]
    refine ⟨?_,?_,by omega⟩
    · rw [plus_eq (by rw [val,p]; exact z),val,p]
    · simp only [Fin.lt_def,p]
      by_cases h : (scan (weightsAt a.index) x.val k).mass ≤ x.val
      · simp [h,not_lt.mpr h,idx]
      · simp [h,lt_of_not_ge h,e]

theorem all_reads (w : ℕ → ℕ) (x : ℕ) (k : ℕ) : (scan w x k).reads = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan,ih]

theorem header_eq (s : Space n L) (r : Rows a.index n) (x : W L) (le : k ≤ L) :
    out k (prefixSum (bank L (weightsAt a.index)) x k) = CPU.header a.index x.val k := by
  obtain ⟨p,q,c⟩ := prefix_eq s r x le
  apply task_ext
  · rw [out,(CPU.header_spec ..).1]
    dsimp only
    rw [p,q]
    exact congrArg (fun j => Header.mk (scan (weightsAt a.index) x.val k).mass
      (scan (weightsAt a.index) x.val k).bucket j) (all_reads _ _ _).symm
  · exact c.trans (CPU.header_spec ..).2.symm

end Spanning.Memory.Register
