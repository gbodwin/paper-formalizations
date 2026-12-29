import TreeSplit
namespace GraphRegularity.Gate.Balanced
open Key.Post TableRun
variable {n : ℕ}
def Range (b : ℕ) (xs : List (Fin n)) := ∀ (j : ℕ) (h : j < xs.length), xs[j].val = b+j
theorem Range.take {b : ℕ} {xs : List (Fin n)} (a : Range b xs) (k : ℕ) : Range b (xs.take k) := by
  intro j h
  rw [List.getElem_take]
  apply a
theorem Range.drop {b : ℕ} {xs : List (Fin n)} (a : Range b xs) (k : ℕ) : Range (b+k) (xs.drop k) := by
  intro j h
  rw [List.getElem_drop,a,add_assoc]

def cost (n h : ℕ) := (2*2^h-1)*(4*n+8)
theorem costStep (n h : ℕ) : cost n (h+1) = cost n h+cost n h+(4*n+8) := by
  have u : 0 < 2^h := by positivity
  unfold cost
  rw [pow_succ,show 2*(2^h*2)-1=2*2^h-1+(2*2^h-1)+1 by omega,add_mul,add_mul,one_mul]

theorem build (v : Fin n) (h b : ℕ) (xs : List (Fin n)) (g : Range b xs)
    (lo : 0 < xs.length) (hi : xs.length ≤ 2^h) (u : 2^h ≤ 2*n) (l : Tape) (p : Prog) :
    Within step (cost n h) (.call n (b+xs.length) xs.length (2^h) l p)
      (.back n b l (code (splitTree v h xs) ++ p)) := by
  induction h generalizing b xs l p with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show xs.length=1 by rw [pow_zero] at hi;omega)
    have e : x.val=b := g 0 (by simp)
    have a := leaf n l p x
    rw [e] at a
    rw [pow_zero,splitTree,List.length_singleton]
    exact a.mono (by simp [cost];omega)
  | succ h ih =>
    rw [pow_succ'] at hi u ⊢
    have hk : 0 < 2^h := by positivity
    rw [splitTree,costStep]
    split
    · rename_i a
      exact ((small n (b+xs.length) xs.length l p _ hk a).trans
        (ih b xs g lo a (by omega) l p)).mono (by omega)
    · rename_i a
      let k := 2^h
      have t := large n (b+xs.length) xs.length l p k hk (by omega)
      have r := ih (b+k) (xs.drop k) (g.drop k) (by rw [List.length_drop];omega)
        (by rw [List.length_drop];omega) (by omega) (pending k l) (.fork::p)
      let y := code (splitTree v h (xs.drop k)) ++ .fork::p
      have s := resume n (b+k) l y k
      have f := ih b (xs.take k) (g.take k) (by rw [List.length_take];omega)
        (by rw [List.length_take];omega) (by omega) l y
      rw [List.length_drop,show b+k+(xs.length-k)=b+xs.length by omega] at r
      rw [List.length_take,min_eq_left (by omega)] at f
      rw [code,List.append_assoc,List.append_assoc,List.singleton_append]
      exact (((t.trans r).trans s).trans f).mono (by omega)
end GraphRegularity.Gate.Balanced
