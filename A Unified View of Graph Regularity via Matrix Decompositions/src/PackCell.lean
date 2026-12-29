import PackEmit
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
variable {i j : Fin n} {z t : Reg}
def neg := bin .minus zero one
theorem c0 (h : Ready n r) :
    Atom A d b r zero (limit n (Wd n b)) 0 := by
  intro s
  refine ⟨_,(zeroT h (d:=Rank.data A d) (e:=env A d (Wd n b) s) (w:=Wd n b) rfl).mono (by unfold limit binTime;omega),⟨?_,Nat.zero_le _⟩,rfl⟩
  change Bits _ ((0:ℚ):ℝ)
  rw [Rat.cast_zero]; exact Bits.zero
theorem c1 (h : Ready n r) :
    Atom A d b r one (limit n (Wd n b)) 1 := by
  intro s
  exact ⟨_,(oneT h (d:=Rank.data A d) (e:=env A d (Wd n b) s) (w:=Wd n b) rfl).mono (by unfold limit binTime;omega),
    ⟨WL.oneBit,Nat.zero_le _⟩,rfl⟩
theorem cm (h : Ready n r) :
    Atom A d b r neg (limit n (Wd n b)) (-1) := by
  intro s
  refine ⟨_,Builds.binT .minus (zeroT h (d:=Rank.data A d) (e:=env A d (Wd n b) s) (w:=Wd n b) rfl) (oneT h (d:=Rank.data A d) (e:=env A d (Wd n b) s) (w:=Wd n b) rfl),
    ⟨⟨?_,WL.oneBit⟩,?_⟩,by simp [Expr.value,eval]⟩
  · change Bits _ ((0:ℚ):ℝ)
    rw [Rat.cast_zero];exact Bits.zero
  · simp [Expr.ops,Rank.ops]
theorem weight (h : Ready n r) (hi : Ref r z i) (hd : W d ≤ b) :
    Atom A d b r (getV 0 z) (limit n (Wd n b)) (d i) := by
  intro s
  have v : d i ≤ W d := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨_,(vectorT h (d:=Rank.data A d) (e:=env A d (Wd n b) s) (w:=Wd n b) rfl (t:=0) (v:=costsQ d) rfl (by decide) hi).mono
    (by unfold limit binTime; omega),⟨WL.natBit (v.trans hd),Nat.zero_le _⟩,rfl⟩
theorem objective (h : Ready n r) (hi : Ref r z i) (hj : Ref r t j) (ha : LP.Input A b) :
    Atom A d b r (getM z t) (limit n (Wd n b)) (A (i,j)) := by
  intro s
  exact ⟨_,(matrixT h (d:=Rank.data A d) (e:=env A d (Wd n b) s) (w:=Wd n b) rfl hi hj).mono (by unfold limit binTime;omega),
    ⟨ha _,Nat.zero_le _⟩,rfl⟩
theorem more (n k : ℕ) : k ≤ chooseTime n k := by unfold chooseTime;dsimp only;omega
theorem enough (n w : ℕ) : limit n w ≤ time n w := (more n _).trans (more n _)
end GraphRegularity.Gate.Pack
