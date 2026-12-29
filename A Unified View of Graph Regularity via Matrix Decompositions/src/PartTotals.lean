import PartPrices
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
def readTime (n D : ℕ) := n*unitCost D+(n*(D+1+1)+1+1)
def costs (d : Fin n → ℕ) := Compact.pack (Addr.row (costsQ d))
theorem readT (d : Fin n → ℕ) :
    read.Runs (readTime n (W d)) (costs d) (W d,Compact.pack (Compact.prices d)) := by
  let l := (List.finRange n).map d
  have e : l.sum = W d := by rw [←List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange];rfl
  have a : records l = costs d := by unfold records l costs Addr.row;rw [List.map_map];rfl
  obtain ⟨h,t⟩ := readList l e.le [] 0
  rw [a,show l.length=n by simp [l]] at h t
  rw [e,List.append_nil,zero_add] at t
  have u := readFlip (costs d).reverse [] (W d)
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at u
  have k := u.mono (Nat.succ_le_succ h)
  exact ⟨_,t.trans (.cons rfl k),rfl,rfl⟩
abbrev Start := ℕ × ℕ × Store × Store
def data (b : ℕ) (A : QMat n) (d : Fin n → ℕ) : Start :=
  (n,b,costs d,Compact.pack (Compact.matrix A))
def introData : Box Start Source :=
  read.route (fun (n,b,h,m) => (h,(n,b,m))) (fun (k,h) (n,b,m) => ((n,b,k),h,m))
theorem introDataT (b : ℕ) (A : QMat n) (d : Fin n → ℕ) :
    introData.Runs (readTime n (W d)) (data b A d) (input b A d) := by
  unfold introData
  apply Box.wiring _ _ _ (n,b,Compact.pack (Compact.matrix A)) (readT d) <;> rfl
end GraphRegularity.Gate.Trial.Partition.Linear
