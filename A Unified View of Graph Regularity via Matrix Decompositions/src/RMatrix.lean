import OccBits
import WMatrix
namespace GraphRegularity.Occ.Word
open GraphRegularity.Machine GraphRegularity.Cost
variable {n b k : ℕ} {A : MatrixQ n} {α : ℚ} {d : DistQ n}

/-- Read each expression once. The source cost model also reserves twenty
slots per node for table lookup, masking, packing and local traversal. -/
def cellPrice (b k : ℕ) := WL.price b k + 20*(k+1)

def cellRun (x : Expr) (h : WL.Valid b k x) : WL.Bill x.value (cellPrice b k) := by
  let p := Expr.run (WL.w b k) x
  have s := Expr.run_ok h.1 (w := Expr.width k b)
    (by unfold Expr.width; gcongr; exact h.2)
  exact ⟨asRat p.1 s.1,p.2+20*(k+1),asRat_ok _,
    Nat.add_le_add_right (s.2.trans (Nat.mul_le_mul_right _ h.2)) _⟩

theorem resultBits {e : Expr} (h : WL.Valid b k e) :
    Bits (Expr.width k b) (e.value:ℝ) :=
  (Expr.valBits h.1).mono (by unfold Expr.width; gcongr; exact h.2)

/-- Share array cells between result and ticks. -/
def vecBill {f : DistQ n} (g : ∀ i, WL.Bill (f i) k) : WL.Bill f (n*k) := by
  let v := Vector.ofFn fun i => let x := g i; (x.out,x.ticks)
  refine ⟨fun i => v[i].1,((List.finRange n).map fun i => v[i].2).sum,?_,?_⟩
  · funext i; simp [v,(g i).exactOut]
  · have l := list_charge (List.finRange n) (fun i => v[i].2) (a := k)
      (fun i _ => by simpa [v] using (g i).within)
    rwa [List.length_finRange] at l

def matBill {f : MatrixQ n} (g : ∀ p, WL.Bill (f p) k) : WL.Bill f (n*(n*k)) := by
  let rows := fun i => vecBill (f := fun j => f (i,j)) (fun j => g (i,j))
  let v := Vector.ofFn fun i => let x := rows i; (x.out,x.ticks)
  refine ⟨fun p => v[p.1].1 p.2,((List.finRange n).map fun i => v[i].2).sum,?_,?_⟩
  · funext ⟨i,j⟩; simpa [v] using congrFun (rows i).exactOut j
  · have l := list_charge (List.finRange n) (fun i => v[i].2) (a := n*k)
      (fun i _ => by simpa [v] using (rows i).within)
    rwa [List.length_finRange] at l

def nodeE (A : MatrixQ n) (α : ℚ) (i : Fin n) :=
  Expr.binary .plus (WL.sumE (fun j => A (i,j))) (.lit α)
def nodeWidth (n b : ℕ) := Expr.width (n+1) b

theorem node_valid (ha : WL.Sized b A) (hα : Bits b (α:ℝ)) (i : Fin n) :
    WL.Valid b (n+1) (nodeE A α i) := by
  have h := WL.sum_ok (x := fun j => A (i,j)) (fun j => ha (i,j))
  exact ⟨⟨h.1,hα⟩,by rw [nodeE,Expr.ops,Expr.ops,add_zero]; exact Nat.succ_le_succ h.2⟩

theorem node_eq (A : MatrixQ n) (α : ℚ) (i : Fin n) :
    (nodeE A α i).value = (RefineRun.tab (Equiv.refl _) (RefineRun.row A α)).1 i := by
  rw [RefineRun.tab_eq]
  simp only [nodeE,Expr.value,eval,WL.sumE,collected,RefineRun.row,RefineRun.binary,
    RefineRun.addUp,Prod.fst_sum,RefineRun.load]

theorem nodeBits (ha : WL.Sized b A) (hα : Bits b (α:ℝ)) :
    WL.Sized (nodeWidth n b) (RefineRun.tab (Equiv.refl _) (RefineRun.row A α)).1 := by
  intro i
  rw [← node_eq]
  exact resultBits (node_valid ha hα i)

def nodeTime (n b : ℕ) := n*cellPrice b (n+1)
def nodeWord (ha : WL.Sized b A) (hα : Bits b (α:ℝ)) :
    WL.Bill (RefineRun.tab (Equiv.refl _) (RefineRun.row A α)).1 (nodeTime n b) :=
  vecBill fun i => by
    let z := cellRun _ (node_valid ha hα i)
    exact ⟨z.out,z.ticks,z.exactOut.trans (node_eq A α i),z.within⟩

variable (P : Part (Fin n))
def inBlock (p t : Fin n × Fin n) :=
  decide (P.f t.1 = P.f p.1) && decide (P.f t.2 = P.f p.2)
def numE (A : MatrixQ n) (p : Fin n × Fin n) :=
  collect fun i => collect fun j =>
    Expr.lit (if inBlock P p (i,j) then A (i,j) else 0)
def denE (d : DistQ n) (p : Fin n × Fin n) :=
  collect fun i => collect fun j =>
    if inBlock P p (i,j) then Expr.binary .mul (.lit (d i)) (.lit (d j)) else .lit 0
def edgeE (A : MatrixQ n) (d : DistQ n) (p : Fin n × Fin n) :=
  Expr.binary .div (numE P A p) (denE P d p)
def residualE (A : MatrixQ n) (d : DistQ n) (p : Fin n × Fin n) :=
  Expr.binary .minus (.lit (A p)) (.binary .mul
    (.binary .mul (.lit (d p.1)) (.lit (d p.2))) (edgeE P A d p))

def edgeOps (n : ℕ) := n*(n+1)+n*(n*2+1)+1
def residualOps (n : ℕ) := 1+edgeOps n+1+1

theorem edge_valid (ha : WL.Sized b A) (hd : WL.Sized b d) (p) :
    WL.Valid b (edgeOps n) (edgeE P A d p) := by
  have hn : WL.Valid b (n*(n+1)) (numE P A p) := by
    apply collectBudget (k := n)
    intro i
    have h := collectBudget (n := n) (b := b) (k := 0)
      (fun j => Expr.lit (if inBlock P p (i,j) then A (i,j) else 0)) (fun j => by
        refine ⟨?_,le_rfl⟩
        change Bits b (((if inBlock P p (i,j) then A (i,j) else 0):ℚ):ℝ)
        split
        · exact ha _
        rw [Rat.cast_zero]; exact Bits.zero)
    simpa using h
  have he : WL.Valid b (n*(n*2+1)) (denE P d p) := by
    apply collectBudget (k := n*2)
    intro i
    apply collectBudget (k := 1)
    intro j
    split
    · exact ⟨⟨hd i,hd j⟩,le_rfl⟩
    · refine ⟨?_,Nat.zero_le _⟩
      change Bits b ((0:ℚ):ℝ)
      rw [Rat.cast_zero]; exact Bits.zero
  exact ⟨⟨hn.1,he.1⟩,Nat.succ_le_succ (Nat.add_le_add hn.2 he.2)⟩

theorem residual_valid (ha : WL.Sized b A) (hd : WL.Sized b d) (p) :
    WL.Valid b (residualOps n) (residualE P A d p) := by
  have h := edge_valid P ha hd p
  refine ⟨⟨ha p,⟨hd _,hd _⟩,h.1⟩,?_⟩
  simp only [residualE,Expr.ops,zero_add,residualOps]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_left h.2 _))

theorem edge_eq (A : MatrixQ n) (d : DistQ n) (p : Fin n × Fin n) :
    (edgeE P A d p).value = (edgeAt A d P p).1 := by
  simp only [edgeE,Expr.value,eval,numE,denE,collected,inBlock,
    edgeAt,RefineRun.binary,RefineRun.numerator,RefineRun.denominator,RefineRun.product,
    RefineRun.addUp,Prod.fst_sum,Fintype.sum_prod_type,RefineRun.keep,RefineRun.load,
    RefineRun.atCell,RefineRun.unary]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (if inBlock P p (i,j) then Expr.binary .mul (.lit (d i)) (.lit (d j)) else Expr.lit 0).value =
    if inBlock P p (i,j) then d i * d j else 0
  split <;> rfl

theorem residual_eq (A : MatrixQ n) (d : DistQ n) (p : Fin n × Fin n) :
    (residualE P A d p).value = (RefineRun.entry A d P.f p).1 := by
  rw [residualE,Expr.value,eval,Expr.value,Expr.value,eval,edge_eq]
  rfl

def blockWidth (n b : ℕ) := Expr.width (residualOps n) (nodeWidth n b)
def edgeWidth (n b : ℕ) := Expr.width (edgeOps n) (nodeWidth n b)
def blockTime (n b : ℕ) := nodeTime n b + n*(n*cellPrice (nodeWidth n b) (residualOps n))
def graphTime (n b : ℕ) := nodeTime n b + n*(n*cellPrice (nodeWidth n b) (edgeOps n))

theorem inputWidth (b n : ℕ) : b ≤ nodeWidth n b := Nat.le_add_left _ _

theorem blockBits (ha : WL.Sized b A) (hα : Bits b (α:ℝ)) :
    WL.Sized (blockWidth n b) (RefineRun.residual (Equiv.refl _) A α P.f).1 := by
  intro p
  unfold RefineRun.residual
  dsimp only
  rw [RefineRun.tab_eq,← residual_eq]
  exact resultBits (residual_valid P (ha.mono (inputWidth b n)) (nodeBits ha hα) p)

theorem edgeBits (ha : WL.Sized b A) (hα : Bits b (α:ℝ)) :
    let u := (RefineRun.tab (Equiv.refl _) (RefineRun.row A α)).1
    WL.Sized (edgeWidth n b)
      (RefineRun.tab (RefineRun.pairs (Equiv.refl (Fin n))) (edgeAt A u P)).1 := by
  intro u p
  rw [RefineRun.tab_eq,← edge_eq]
  exact resultBits (edge_valid P (ha.mono (inputWidth b n)) (nodeBits ha hα) p)

def blockWord (ha : WL.Sized b A) (hα : Bits b (α:ℝ)) :
    WL.Bill (RefineRun.residual (Equiv.refl (Fin n)) A α P.f).1 (blockTime n b) := by
  let u := nodeWord ha hα
  have hd : WL.Sized (nodeWidth n b) u.out := by
    rw [u.exactOut]
    exact nodeBits ha hα
  let t := matBill (f := fun p => (RefineRun.entry A u.out P.f p).1)
    (k := cellPrice (nodeWidth n b) (residualOps n)) fun p => by
      let g := cellRun _ (residual_valid P (ha.mono (inputWidth b n)) hd p)
      exact ⟨g.out,g.ticks,g.exactOut.trans (residual_eq P A u.out p),g.within⟩
  refine ⟨t.out,u.ticks+t.ticks,?_,Nat.add_le_add u.within t.within⟩
  rw [t.exactOut,u.exactOut]
  funext p
  exact (RefineRun.tab_eq _ _ p).symm

def graphWord (ha : WL.Sized b A) (hα : Bits b (α:ℝ)) :
    WL.Bill ((RefineRun.tab (Equiv.refl (Fin n)) (RefineRun.row A α)).1,
      (RefineRun.tab (RefineRun.pairs (Equiv.refl (Fin n)))
        (edgeAt A (RefineRun.tab (Equiv.refl (Fin n)) (RefineRun.row A α)).1 P)).1)
      (graphTime n b) := by
  let u := nodeWord ha hα
  have hd : WL.Sized (nodeWidth n b) u.out := by
    rw [u.exactOut]
    exact nodeBits ha hα
  let t := matBill (f := fun p => (edgeAt A u.out P p).1)
    (k := cellPrice (nodeWidth n b) (edgeOps n)) fun p => by
      let g := cellRun _ (edge_valid P (ha.mono (inputWidth b n)) hd p)
      exact ⟨g.out,g.ticks,g.exactOut.trans (edge_eq P A u.out p),g.within⟩
  refine ⟨(u.out,t.out),u.ticks+t.ticks,?_,Nat.add_le_add u.within t.within⟩
  rw [t.exactOut,u.exactOut]
  refine Prod.ext rfl ?_
  funext p
  exact (RefineRun.tab_eq _ _ p).symm

end GraphRegularity.Occ.Word
