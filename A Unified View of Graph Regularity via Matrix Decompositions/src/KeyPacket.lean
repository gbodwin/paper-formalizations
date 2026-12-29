import KeyAggregate
namespace GraphRegularity.Gate.Blocks.Packet
open Machine Addr Occ.Word
variable {n b U : ℕ} (P : Occ.Part (Fin n)) (q : OracleQ n) (M : MatrixQ n)
def vec (i : Fin (P.k*P.k)) := Ask.amount q (localM P (finProdFinEquiv.symm i) M)
theorem size (h : WL.Sized (blockWidth n b) M) :
    WL.Sized (nextWidth n b) (vec P q M) := by
  intro i
  have t := RR.one_width q 0 h P (finProdFinEquiv.symm i)
  rw [(RR.one q 0 h P (finProdFinEquiv.symm i)).exactOut] at t
  exact t.mono (Nat.le_add_left _ _)
theorem count : P.k*P.k ≤ residualOps n := by
  have k : P.k ≤ n := by simpa using P.size
  have u : P.k*P.k ≤ n*(n+1) := Nat.mul_le_mul k (k.trans (Nat.le_succ _))
  unfold residualOps edgeOps
  omega
theorem data (w : ℕ) :
    Stream.amounts P q M w (Occ.Stack.pairsList P.k) =
      table w ((List.finRange (P.k*P.k)).map (vec P q M)) := by
  simp only [Stream.amounts,Occ.Stack.pairsList,table,List.flatMap_map,vec]

variable (A : MatrixQ n) (δ : ℚ)
def R (P : Occ.Part (Fin n)) (A : MatrixQ n) (δ : ℚ) :=
  (RefineRun.residual (Equiv.refl _) A δ P.f).1
theorem score (U : ℕ) : (∑ i, vec P q (R P A δ) i) =
    (Occ.tick (RR.config q U true A δ) P).score := by
  let f := fun x => Ask.amount q (localM P x (R P A δ))
  have h := RR.inspect_eq q U P true A δ
  change _ = (Occ.sample (RR.config q U true A δ) P).1.2
  rw [← h]
  exact Equiv.sum_comp finProdFinEquiv.symm f
theorem flat (f : Stream.Pair P → Cut (Fin n)) (l : List (Stream.Pair P)) :
    Occ.Stack.Tr.packed (l.flatMap fun i => Occ.Stack.weakFields (f i)) (List.finRange n) =
      l.flatMap fun x => reply (f x) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,← ih]
    simp only [reply,Occ.Stack.Tr.packed,Occ.Stack.tape,List.map_append,List.flatMap_append]
theorem masks (U : ℕ) : Stream.cuts P q (R P A δ) (Occ.Stack.pairsList P.k) =
    Occ.Stack.extra (RR.config q U true A δ) P := by
  simp only [Occ.Stack.extra,Occ.Stack.cuts,RR.config,↓reduceIte,Occ.Stack.strongFields,
    RefineRun.strong,RefineRun.tab_eq]
  exact (flat P (fun x => q (localM P x (R P A δ))) _).symm
end GraphRegularity.Gate.Blocks.Packet
