import VFTEmulators.Minimum
namespace VFTEmulators.Online.Min
open Finset Node Job
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {c : Tape m d} {x y : Node m}

def level : Node m → ℕ
  | t => 3
  | b | v => 2
  | a | u => 1
  | _ => 0

theorem three (F : Finset (Node m)) (hx : level x = 0) :
    (3 : ℝ≥0∞) ≤ dist (G m) unitW F x t := by
  have L : ∀ x y : Node m, Adj (G m) x y → level y ≤ level x + 1 := by
    intro x y e
    obtain ⟨j,_,eq⟩ := mem_image.mp e.2
    change s((ends j).1,(ends j).2) = s(x,y) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      cases j <;> simp [ends,level]
  have lip : ∀ x y : Node m, x ∉ F → y ∉ F →
      Adj (G m) x y → (level y : ℝ≥0∞) ≤ level x + unitW x y := by
    intro x y _ _ e
    rw [unitW]
    exact_mod_cast L x y e
  simpa [level] using potential (G m) unitW F level lip (x := x) (y := t) hx

theorem twig_far (c : Tape m d) (i : Fin m) :
    (5 : ℝ≥0∞) < cost (G m) (H c (twig i)) unitW {a} (leaf i) z := by
  apply lt_of_lt_of_le (by norm_num : (5 : ℝ≥0∞) < 3 + 3)
  apply le_dist
  intro val p
  cases p with
  | @cons _ y _ price _ e tail =>
    have hy : y = t := by
      have free : y ∉ ({a} : Finset (Node m)) := tail.start
      rcases classify e.2 with mem|⟨_,j,_,eq⟩
      · obtain ⟨r,_,lt,eq⟩ := prior_iff.mp mem
        cases r <;> simp [time,ends] at eq lt free <;> grind
      simp at eq
      grind
    subst y
    apply add_le_add (three _ rfl)
    have back : (3 : ℝ≥0∞) ≤ dist (G m) unitW {a} t z := by
      rw [reverse_cost (w := unitW) (fun _ _ => rfl)]
      exact three _ rfl
    exact back.trans ((no_contraction _ _ _ _ _ _).trans (dist_le tail))

theorem brace_far (c : Tape m d) :
    (5 : ℝ≥0∞) < cost (G m) (H c brace) unitW {a} b u := by
  rw [show cost (G m) (H c brace) unitW {a} b u = cost (G m) (H c brace) unitW {a} u b from cost_swap _ _ (fun _ => 1) _ _ _]
  apply lt_of_lt_of_le (show (5 : ℝ≥0∞) < ⊤ by norm_num)
  apply le_dist
  intro val p
  cases p with
  | @cons _ y _ price _ e tail =>
    have free : y ∉ ({a} : Finset (Node m)) := tail.start
    rcases classify e.2 with mem|⟨_,j,_,eq⟩
    · obtain ⟨r,_,lt,eq⟩ := prior_iff.mp mem
      cases r <;> simp [time,ends] at eq lt free <;> grind
    simp at eq

def height (c : Tape m d) : Node m → ℕ
  | v => 6
  | t => 5
  | a | z => 1
  | leaf i => if (c (bridge,leaf i,t)).val = 0 then 2 else 1
  | _ => 0

theorem sp_lipschitz (hx : x ∉ ({b} : Finset _)) (hy : y ∉ ({b} : Finset _))
    (mem : s(x,y) ∈ priorEdges c test) : height c y ≤ height c x + 1 := by
  obtain ⟨j,takeJ,lt,eq⟩ := prior_iff.mp mem
  have step : ∀ x y, ends j = (x,y) → x ∉ ({b} : Finset _) → y ∉ ({b} : Finset _) →
      height c y ≤ height c x + 1 ∧ height c x ≤ height c y + 1 := by
    rintro x y h nx ny
    rw [Prod.ext_iff] at h
    obtain ⟨rfl,rfl⟩ := h
    cases j <;> simp [ends,height,time,take,success] at lt nx ny takeJ ⊢ <;> split <;> omega
  rcases eq with h|h
  · exact (step _ _ h hx hy).1
  exact (step _ _ h hy hx).2

theorem test_far (c : Tape m d) : (5 : ℝ≥0∞) < cost (G m) (H c test) unitW {b} u v := by
  have L : ∀ x y, x ∉ ({b} : Finset _) → y ∉ ({b} : Finset _) →
      Adj (H c test) x y → (height c y : ℝ≥0∞) ≤ height c x + dist (G m) unitW {b} x y := by
    intro x y hx hy e
    rcases classify e.2 with mem|⟨_,i,hit,eq⟩
    · have one : 1 ≤ dist (G m) unitW {b} x y := by
        apply le_dist
        intro t p
        cases p with
        | nil => exact (e.1 rfl).elim
        | cons => exact le_self_add
      exact le_trans (by exact_mod_cast sp_lipschitz hx hy mem) (add_le_add le_rfl one)
    unfold success at hit
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact le_trans (by norm_num [height,hit]) (add_le_add le_rfl (three _ rfl))
    exact le_trans (by norm_num [height,hit]) le_self_add
  have six := potential (H c test) _ {b} (height c) L (x := u) (y := v) rfl
  exact lt_of_lt_of_le (by norm_num [height]) six

theorem force_min (r : Job m) (chosen : take c r) :
    forces (G m) (H c r) unitW 2 5 (ends r).1 (ends r).2 (prefer r) := by
  by_cases e : prefer r = faults r
  · rw [e]
    exact forced r chosen
  refine ⟨?_,?_,?_,?_⟩
  · cases r <;> simp [prefer]
  · cases r <;> simp [ends,prefer]
  · cases r <;> simp [ends,prefer]
  cases r <;> simp [prefer,faults,unitW,ends] at e ⊢
  · exact brace_far c
  · exact twig_far c _
  · exact test_far c

end
end VFTEmulators.Online.Min
