import SymTurn
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
variable {r : ℕ} (D : Prefix n r)
def accumulate (l : List (Fin r)) : MatrixQ n :=
  l.foldl (fun m i => double m (D.mask i) (D.coef i)) 0
theorem extend (l : List (Fin r)) (i : Fin r) :
    accumulate D (l++[i]) = double (accumulate D l) (D.mask i) (D.coef i) := by
  simp [accumulate]
theorem bounded (hc : ∀ i, Bits (k+4) (D.coef i:ℝ)) (l : List (Fin r)) :
    WL.Sized (limit k (2*l.length)) (accumulate D l) := by
  induction l using List.reverseRecOn with
  | nil => intro p; simp [accumulate];exact Bits.zero
  | append_singleton l i ih =>
    rw [extend,List.length_append,List.length_singleton,show 2*(l.length+1)=2*l.length+1+1 by omega]
    exact plusOne (plusOne ih _ (halfBits (hc i))) _ (halfBits (hc i))
def gm (l : List (Fin r)) := l.flatMap fun i => reply (D.mask i)
def gt (l : List (Fin r)) := l.flatMap fun i => reply (turned (D.mask i))
def gq (w : ℕ) (l : List (Fin r)) := l.flatMap fun i => record w (D.coef i)
def gh (w : ℕ) (l : List (Fin r)) := l.flatMap fun i => record w (D.coef i/2)
def stage (w j : ℕ) (τ : ℚ) (l t : List (Fin r)) : Work :=
  (n,header w n j τ,mcode w (accumulate D l),gm D t,gq D w t,gm D l.reverse,gh D w l.reverse,
    gt D l.reverse,gh D w l.reverse)
theorem single (hc : ∀ i, Bits (k+4) (D.coef i:ℝ)) (κ j : ℕ) (τ : ℚ)
    (l t : List (Fin r)) (i : Fin r) (hl : l.length < n^2) :
    let w := wd n k κ
    turn.Runs (turnCost n w) (stage D w j τ l (i::t)) (stage D w j τ (l++[i]) t) := by
  intro w
  simp only [stage,extend,List.reverse_append,List.reverse_singleton,List.singleton_append,
    gm,gq,gt,gh,List.flatMap_cons]
  exact turnT (bounded D hc l) (by omega) (hc i) κ j τ (D.mask i) _ _ _ _ _ _
def all (r : ℕ) := (List.finRange r).reverse
def result (D : Prefix n r) := accumulate D (all r)
def streams (w : ℕ) : Grid × Store × Grid × Store :=
  (gm D (List.finRange r),gh D w (List.finRange r),gt D (List.finRange r),gh D w (List.finRange r))
theorem writeT (hc : ∀ i, Bits (k+4) (D.coef i:ℝ)) (hr : r ≤ n^2) (κ j : ℕ) (τ : ℚ) :
    let w := wd n k κ
    let h := header w n j τ
    turn.repeatK.Runs (Box.repeatTime (n^2) (turnCost n w))
      (r,n,h,mcode w (0 : MatrixQ n),masks D,coeffs w D,[],[],[],[])
      (r,n,h,mcode w (result D),[],[],streams D w) := by
  intro w h
  let L := all r
  have len : L.length = r := by simp [L,all]
  have z := Box.repeatT (P:=turn) (r:=r) (k:=turnCost n w)
    (fun i => stage D w j τ (L.take i) (L.drop i)) (by
      intro i hi
      have u : i < L.length := by omega
      rw [List.drop_eq_getElem_cons u,List.take_succ_eq_append_getElem u]
      exact single D hc κ j τ _ _ _ (by simp;omega))
  have y := z.mono (show Box.repeatTime r (turnCost n w) ≤ Box.repeatTime (n^2) (turnCost n w) by
    unfold Box.repeatTime;gcongr)
  rw [List.take_of_length_le len.le,List.drop_eq_nil_of_le len.le] at y
  simpa only [h,stage,streams,List.take_zero,List.drop_zero,L,all,gm,gq,gt,gh,List.reverse_nil,List.flatMap_nil,
    List.reverse_reverse,masks,coeffs,histEq,← List.map_reverse,List.flatMap_map,Function.comp_def,
    result,accumulate,List.foldl_nil] using! y
end GraphRegularity.Gate.Trial.Symmetric
