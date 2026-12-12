import LightEFTSpanners.CorrectedPaidReduction

/-! Charge the forward traversal and the lifts on return. Both the
edge table and the color table cross the recursion boundary as data. -/
namespace LightEFTSpanners.Pack.Meter
open Finset
variable {n k : ℕ} {E : Type*} [DecidableEq E] {D : Finset E} {es : List E}
  {G : Net (Fin n) E}

def layer (n m k : ℕ) := tablePass n m k + reductionFee n m k
def descentFee (n m k fuel : ℕ) := tablePass n m k + fuel*layer n m k

def finish (n m k : ℕ) : ColorTable E k × ℕ :=
  (freeze (List.finRange k) (fun _ => ∅),tablePass n m k)

def walk (es : List E) (k : ℕ) :
    ℕ → EndTable n E → Finset E → ColorTable E k × ℕ :=
  Nat.rec (fun _ _ => finish n es.length k) (fun _ recCall g d =>
    if d.Nonempty then
      let s := next (read g) d es k
      let A := recCall (freeze es s.1.net) s.1.edges
      let C := freeze (List.finRange k) (s.1.lift (read A.1))
      (C,tablePass n es.length k + s.2 + A.2)
    else finish n es.length k)

theorem walk_succ (g : EndTable n E) (d : Finset E) (es : List E) (k r : ℕ) :
    walk es k (r+1) g d =
    if d.Nonempty then
      let s := next (read g) d es k
      let A := walk es k r (freeze es s.1.net) s.1.edges
      let C := freeze (List.finRange k) (s.1.lift (read A.1))
      (C,tablePass n es.length k + s.2 + A.2)
    else finish n es.length k := rfl

theorem descend_succ (g : EndTable n E) (d : Finset E) (es : List E) (k r : ℕ) :
    descend es k (r+1) g d =
    if d.Nonempty then
      let s := reduce (read g) d es k
      let A := descend es k r (freeze es s.net) s.edges
      freeze (List.finRange k) (s.lift (read A))
    else freeze (List.finRange k) (fun _ => ∅) := rfl

theorem walk_spec (hk : 0 < k) (h : EvenNet G D) (hes : ∀ e ∈ D, e ∈ es)
    (fuel : ℕ) :
    (walk es k fuel (freeze es G) D).1 = descend es k fuel (freeze es G) D ∧
    (walk es k fuel (freeze es G) D).2 ≤ descentFee n es.length k fuel := by
  induction fuel generalizing G D with
  | zero => exact ⟨rfl,by simp [walk,finish,descentFee]⟩
  | succ r ih =>
    rw [walk_succ,descend_succ,read_freeze]
    by_cases hd : D.Nonempty
    · rw [ite_eq_left hd,ite_eq_left hd]
      dsimp only
      obtain ⟨he,hb⟩ := next_spec G hes k
      rw [he]
      obtain ⟨hs,_,hc,_⟩ := reduce_spec h hes hd hk
      obtain ⟨hy,hc'⟩ := ih hc (fun e hm => hes e (hs hm))
      rw [hy]
      refine ⟨rfl,?_⟩
      unfold descentFee at *
      rw [Nat.succ_mul]
      have hl : tablePass n es.length k + (next G D es k).2 ≤ layer n es.length k :=
        Nat.add_le_add_left hb _
      omega
    · rw [ite_eq_right hd,ite_eq_right hd]
      exact ⟨rfl,Nat.le_add_right _ _⟩

end LightEFTSpanners.Pack.Meter
