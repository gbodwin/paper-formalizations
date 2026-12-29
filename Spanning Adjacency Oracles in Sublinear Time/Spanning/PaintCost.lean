import Spanning.Paint
import Spanning.EarlyScan

namespace Spanning.Scan
open Color Multi Finset
variable {n : ℕ}

theorem paint_price (I : Input n) (F : Finset ℕ) (w : Vertex n → ℕ)
    (xs : List (Vertex n)) (nd : xs.Nodup) :
    (paintAll I F w xs).2 = ∑ v ∈ xs.toFinset, if w v ∉ F then deg I.graph v else 0 := by
  induction xs with
  | nil => simp [paintAll]
  | cons x xs ih =>
    obtain ⟨no,good⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using no),paintAll]
    by_cases h : w x ∉ F
    · simp [h,ih good,degree_match,add_comm]
    · simp only [h,ite_false,ih good,zero_add]

theorem center_price (I : Input n) (l j : ℕ) (w : Vertex n → ℕ) :
    (paintAll I (excluded l j) w univ.toList).2 = centerReads I.graph l j w := by
  rw [paint_price _ _ _ _ (nodup_toList _),toList_toFinset,centerReads,
    Sampling.total,chosen,sum_filter]

def install (F : Finset ℕ) (w : Vertex n → ℕ) (a : Names n) : Names n :=
  fun v => if w v ∉ F then some v else a v

theorem installed (I : Input n) (l j : ℕ) (w : Vertex n → ℕ) (v : Vertex n) :
    let F := excluded l j
    let a := paintAll I F w univ.toList
    install F w a.1 v = assign I.graph F w v := by
  simp only [install,painted,assign]

theorem assigned_at (I : Input n) (l j : ℕ) (w : Vertex n → ℕ) (v : Vertex n)
    (high : volume I.graph ≤ n*l^2) {o : Rows n} (a : ∀ v, o v ∈ sequenceAt I.graph l v) :
    let F := excluded l j
    let t := paintAll I F w univ.toList
    install F w t.1 v = first I.graph o F w v := by
  have q := a v
  rw [sequenceAt,ite_eq_left high,mem_singleton] at q
  simp only [install,painted,first,q]

end Spanning.Scan
