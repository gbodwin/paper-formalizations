import RankRead
namespace GraphRegularity.Gate.Rank
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w : ℕ} {A : QMat n} {d : Fin n → ℕ} {C D : Pair n} {e : Env}
def rankCode := bin .minus zero (bin .div (bin .mul num num) (bin .mul (vol false) (vol true)))
def program := rankCode ⋉ .save
def cost (n w : ℕ) :=
  let a := cutTime n w
  let u := volTime n w
  binTime (cap n w) (binTime (binTime a a) (binTime u u))+saveTime w (ops n)+1
def beginAt (n : ℕ) (m : Store) (r : Rows) := S.go [program] (fresh n) ⟨m,r,[]⟩ []
def endAt (n : ℕ) (m : Store) (r : Rows) (x : Store) := S.go [] (fresh n) ⟨m,r,x⟩ []
theorem compute (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p) (d : Fin n → ℕ) (C : Pair n) :
    let w := precision n (b+W d)
    let m := memory w (data A d)
    Within Addr.step (cost n w) (beginAt n m (Level.encode C))
      (endAt n m (Level.encode C) (record w (score A d C))) := by
  intro w m
  let e : Env := ⟨m,Level.encode C,[]⟩
  have hm : e.mem = memory w (data A d) := rfl
  have hg : e.grid = Level.encode C := rfl
  have u := readNum hm hg
  have a := Builds.binT .minus (zeroT (loopReady n).toReady (d:=data A d) hm)
    (Builds.binT .div (u.binT .mul u) ((readVol hm hg false).binT .mul (readVol hm hg true)))
  have g := valid h d C
  have t := commit (x:=formula A d C) a g.1 g.2
  dsimp only at t
  rw [value hn] at t
  simpa only [store,e,List.append_nil] using! t []
end GraphRegularity.Gate.Rank
