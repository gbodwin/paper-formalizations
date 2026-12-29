import KeyAdd
namespace GraphRegularity.Gate.Blocks.Sum
open Machine Addr Occ.Word
variable {n k b : ℕ}
def time (n k b : ℕ) :=
  let w := resWidth n b
  k*(w+1)+1+(k*(w+1)+1)+(w+1)+(w+1+1)+cost n k b
def final (m : Store) (w : ℕ) (f : Fin k → ℚ) (v : ℚ) :=
  State.run m (.go [] (fresh k) (store (input w f) (record w v)) [])
theorem aggregate (d : Data n) (f : Fin k → ℚ) (h : WL.Sized b f) (hk : k ≤ residualOps n) :
    let w := resWidth n b
    let m := memory w d
    Within step (time n k b) (.count m (table w ((List.finRange k).map f)) [] 0)
      (final m w f (∑ i, f i)) := by
  intro w m
  let xs := (List.finRange k).map f
  let t := table w xs
  let d' := table w (1 :: (Addr.rows d).flatMap Addr.row)
  have fix : record w 0 ++ d' = m := (table_cons _ _ _).symm
  have len : xs.length = k := by simp [xs]
  have p := countT m [] 0 w xs
  have u := backT m t.reverse [] k
  have a := copyT d' t [] k w (0:ℚ).num.natAbs (0:ℚ).den (decide ((0:ℚ).num < 0))
  have c := putT d' t (record w 0).reverse k
  have g := ((execute f h hk) []).lift (g := step) (.run m)
    (by intro i j e; simp only [step,e,Option.map_some])
  rw [List.append_nil,len,zero_add] at p
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,show t.length = k*(w+1) by
    simp [t,len]] at u
  change Trace step (w+1) (.copy (record w 0 ++ d') t [] k)
    (.put d' t ((record w 0).reverse ++ []) k) at a
  rw [fix,List.append_nil] at a
  rw [List.length_reverse,List.reverse_reverse,Stream.sizeRecord,fix,
    show record w 0 ++ t = (input w f).mem from (table_cons _ _ _).symm] at c
  exact (Within.exactT (((p.trans u).trans a).trans c)).trans g
end GraphRegularity.Gate.Blocks.Sum
