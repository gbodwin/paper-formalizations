import RankCompare
namespace GraphRegularity.Gate.Rank
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w : ℕ} {A : QMat n} {d : Fin n → ℕ} {C D : Pair n} {e : Env}
def choice (A : QMat n) (d : Fin n → ℕ) (D : Pair n) :=
  Search.scan (Search.num A) (costsQ d) D
theorem scan (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p) (d : Fin n → ℕ)
    (D : Pair n) (l y : List (Pair n)) :
    let w := precision n (b+W d)
    Within step (l.length * per n w) (ready w A d (y++l) D)
      (ready w A d y (choice A d D l)) := by
  intro w
  induction l generalizing y with
  | nil => rw [List.append_nil,List.length_nil,zero_mul]; exact .exactT (.refl _)
  | cons c l ih =>
    have u := ih (y++[c])
    rw [List.append_assoc,List.singleton_append] at u
    have v : choice A d D (c::l) = best A d c (choice A d D l) := by
      simp only [best,better hn]
      rfl
    rw [v,List.length_cons,Nat.succ_mul]
    exact u.trans (advance h hn d c _ y)

def time (n w k : ℕ) :=
  n+1+(cost n w+((k*(2*n+1)+1)+(k*per n w+1)+1))
def result (w : ℕ) (A : QMat n) (d : Fin n → ℕ) (D : Pair n) :=
  State.done n (memory w (data A d)) (Level.encode D) (record w (score A d D))
theorem machine (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p) (d : Fin n → ℕ) (l : List (Pair n)) :
    let w := precision n (b+W d)
    Within step (time n w l.length) (start n (memory w (data A d)) (Level.masks l))
      (result w A d (choice A d (allPair n) l)) := by
  intro w
  let m := memory w (data A d)
  let a := Level.masks l
  let c := allPair n
  have v := (compute h hn d c).lift (g:=step) (.seed a)
    (by intro i j e; simp only [step,e])
  have p := turnT n m [] (Level.encode c) (record w (score A d c)) (Level.masks l)
  rw [List.append_nil,sizeList] at p
  have g := scan h hn d c l []
  exact (seedT n m a).trans (v.trans (.cons rfl (p.trans (g.trans (.one rfl)))))

def budget (n b a : ℕ) := time n (precision n (b+a)) (2*n*(a^2*n^2))
theorem optimum {L : DenseOptimizer n} (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hl : LP.Exact (asLP L)) (hw : 0 < W d) :
    let w := precision n (b+W d)
    let o := LP.adapter (asLP L)
    let u := PositiveSelector.pool o A d
    let D := PositiveSelector.winner o A d
    (Trace.advance step)^[budget n b (W d)] (start n (memory w (data A d)) (Level.masks u)) =
      result w A d D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (matrix A) (costs d) C| ≤ |Layers.ratio (matrix A) (costs d) D| := by
  intro w o u D
  obtain ⟨E,e,x,y,z⟩ := absolute hn (LP.solves hl A d) hw
  rw [PositiveSelector.select,ite_eq_right hw.ne'] at e
  have eq : D = E := Option.some.inj e
  subst E
  refine ⟨Within.run ((machine h hn d u).mono ?_) rfl,x,y,z⟩
  unfold budget time
  have v : u.length ≤ 2*n*((W d)^2*n^2) := PositiveSelector.count o A d
  gcongr
end GraphRegularity.Gate.Rank
