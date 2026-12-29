import AddrEndpoint
namespace GraphRegularity.Gate.Addr
open Machine Cost Occ.Word
variable {n b : ℕ} {A : MatrixQ n} {α : ℚ}
def seed (A : MatrixQ n) (α : ℚ) : Data n := ⟨A,fun _ => α,0,0⟩
def weighted (A : MatrixQ n) (α : ℚ) : Data n :=
  {seed A α with u := (RefineRun.tab (Equiv.refl _) (RefineRun.row A α)).1}
def weights := each .p (bin .plus (total .j zero (getM .p .j)) (getV 0 .p) ⋉ .save)
def weightsTime (n B : ℕ) :=
  let w := resWidth n B
  let c := cap n w
  eachTime n (binTime (sumTime n c c) c + saveTime w (residualOps n)+1)

theorem rowCap (n : ℕ) : n+1 ≤ residualOps n := by
  unfold residualOps edgeOps
  simp only [mul_add,mul_one]
  omega

theorem weightsT {B : ℕ} (ha : WL.Sized b A) (hp : Bits b (α:ℝ)) (hb : b ≤ B) :
    let w := resWidth n B
    let e : Env := ⟨memory w (seed A α),[],[]⟩
    Runs weights (weightsTime n B) (fresh n) e [] (fresh n) (store e (vcode w (weighted A α).u)) [] := by
  intro w e
  unfold weights weightsTime
  dsimp only
  rw [vcode_eq]
  apply batch (n := n) (r := fresh n) .p rfl (by decide) rfl
  intro i t
  have a := (loopReady n).set .p i.val (.inl rfl)
  have hm : (store e t).mem = table w (cells (seed A α)) := rfl
  have u := vectorT a.toReady hm (v := (seed A α).u) (t := 0) rfl (by decide)
    (z := .p) (i := i) ⟨by simp [put],by decide,by decide⟩
  have g := totalT .j a.hn (by decide) a.hj (zeroT a.toReady hm)
    (fun j => Expr.lit (A (i,j))) (a := getM .p .j) (k := cap n w) (by
      intro j
      exact matrixT (a.toReady.set .j j.val (by decide) (by decide) (by decide)) hm
        (u := .p) (v := .j) (i := i) (j := j) ⟨by simp [put],by decide,by decide⟩
        ⟨by simp [put],by decide,by decide⟩)
  have h := node_valid (ha.mono hb) (hp.mono hb) i
  have z := commit (x := nodeE A α i) (g.binT .plus u) h.1 (h.2.trans (rowCap n))
  dsimp only at z
  rw [node_eq] at z
  exact z

def rest (w : ℕ) (d : Data n) := vector w d.x ++ (vector w d.y ++ mcode w d.M)
theorem formatU (w : ℕ) (d : Data n) :
    memory w d = table w [0,1] ++ (vcode w d.u ++ rest w d) := by
  rw [memory,formatX]
  simp [headX,rest,vector,vcode,table]
def weightBill (n B : ℕ) := applyTime n (resWidth n B) 0 (weightsTime n B) n
theorem prepare {B : ℕ} (ha : WL.Sized b A) (hp : Bits b (α:ℝ)) (hb : b ≤ B) :
    let w := resWidth n B
    Within tick (weightBill n B) (beginAt weights 0 n (memory w (seed A α)) [])
      (.done (fresh n) [] (memory w (weighted A α))) := by
  intro w
  have t := weightsT ha hp hb
  have h := installT t w 0 n [0,1] (vcode w (seed A α).u) (rest w (seed A α))
    (by simp) (formatU w _) (by simp [vcode,row,w]) (by simp [vcode,row,w])
  rw [formatU w (weighted A α)]
  exact h
end GraphRegularity.Gate.Addr
