import KeyFork
namespace GraphRegularity.Gate.Key
open Machine TableRun
variable {n r b D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n))
def fields := (indices r).flatMap fun i => encode (tag C i)
def frame (w : DistQ n) (D : ℕ) (t : Dynamic.Tree (Fin n)) :=
  encode (mark (labels t)) ++ Pool.saved (vs n) (build w C D t).1
theorem count (w : DistQ n) (D : ℕ) (t : Dynamic.Tree (Fin n)) :
    (build w C D t).1.length ≤ Join.cap n D r := by
  simpa [Join.cap] using TableRun.size w C D t
def capacity (n D r : ℕ) := n+1+Join.cap n D r*(n+1)
theorem space (w : DistQ n) (D : ℕ) (t : Dynamic.Tree (Fin n)) :
    (frame C w D t).length ≤ capacity n D r := by
  rw [frame,List.length_append,encLen,Pool.savedSize,show (vs n).length = n by simp [vs]]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (count C w D t)) _
theorem totalMono (n r b : ℕ) {i j : ℕ} (h : i ≤ j) :
    total n r b i ≤ total n r b j := by
  unfold total
  exact Nat.add_le_add (Nat.mul_le_mul h (rowMono n r b h))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.mul_le_mul_right _ h)))

def nodeTime (n r b D : ℕ) :=
  let k := Join.cap n D r
  n+1+(n+1)+Join.bound n D r+
    (k*(n+1)+1+1)+(total n r b (k*k)+(Write.time n+1+1))

theorem combine [NeZero n] (h : Input b D w) (s t : Dynamic.Tree (Fin n)) :
    let a := bank n r
    let m := mem b w D
    Within Fork.step (nodeTime n r b D)
      (.unite a m (fields C) (frame C w D s) (frame C w D t) [])
      (.done a m (fields C) (frame C w D (.fork s t))) := by
  intro a m
  let U := labels s ∪ labels t
  let X := (build w C D s).1
  let Y := (build w C D t).1
  let v := vs n
  let k := Join.cap n D r
  let raw := Pool.input v (merge X Y)
  have hv : v.length = n := by simp [v,vs]
  have p := Fork.prepare a m (fields C) (Pool.saved v X) (Pool.saved v Y) (labels s) (labels t)
  have q := (Within.fromRun (Join.fork v (by simp [hv]) w C D s t)).lift
    (g := Fork.step) (.join a m (suffix C U)) (by intro i j e; simp only [Fork.step,e])
  rw [hv] at q
  have l := Fork.drainT a m (suffix C U) (Pool.saved v Y) raw
  rw [Pool.savedSize,hv] at l
  have y : Y.length ≤ k := count C w D t
  have d := (Within.exactT l).mono (Nat.succ_le_succ (Nat.mul_le_mul_right _ y))
  have hu : ∀ Z ∈ merge X Y, Z ⊆ U := by
    intro Z hz
    obtain ⟨x,hx,z,hy,rfl⟩ := merge_mem.mp hz
    unfold U; rw [labels_eq,labels_eq]
    exact Finset.union_subset_union (sound w C D s x hx) (sound w C D t z hy)
  have cap : (merge X Y).length ≤ k*k := by
    rw [merge_length]; exact Nat.mul_le_mul (count C w D s) y
  have e := ((compressed C U h _ hu).mono (totalMono _ _ _ cap)).lift
    (g := Fork.step) Fork.State.sort (by intro i j z; simp only [Fork.step,z])
  have f := (Write.candidate false (mask v U) (fields C)
    (Pool.saved v (keep C U w D (merge X Y)))).lift (g := Fork.step) (.label a m)
    (by intro i j z; simp only [Fork.step,z])
  rw [show (mask v U).length = n by simp [mask,hv]] at f
  exact (((Within.exactT p).trans q).trans (.cons rfl d)).trans
    (e.trans (.cons rfl ((Within.exactT f).trans (.one rfl))))
end GraphRegularity.Gate.Key
