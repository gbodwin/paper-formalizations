import VFTEmulators.FanEdges
namespace VFTEmulators.Online
open Finset Node Job
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {c : Tape m d} {x y : Node m}

theorem potential {V : Type} (J : Graph V) (w : Weight V) (F : Finset V)
    (level : V → ℕ)
    (lip : ∀ x y, x ∉ F → y ∉ F → Adj J x y →
      (level y : ℝ≥0∞) ≤ level x + w x y)
    {x y : V} (zero : level x = 0) :
    (level y : ℝ≥0∞) ≤ dist J w F x y := by
  apply le_dist
  intro a r
  suffices aux : ∀ {u v t}, Route J w F u v t → (level v : ℝ≥0∞) ≤ level u + t by
    simpa [zero] using aux r
  intro u v t h
  induction h with
  | nil => simp
  | @cons u v z b hu e q ih =>
    rw [← add_assoc]
    exact ih.trans (add_le_add (lip u v hu q.start e) le_rfl)

def baseLevel : Node m → ℕ
  | t => 3
  | v => 2
  | u | z => 1
  | _ => 0

def height (c : Tape m d) : Node m → ℕ
  | v => 6
  | t => 5
  | z => 1
  | leaf i => if (c (bridge,leaf i,t)).val = 0 then 2 else 1
  | _ => 0

theorem input_cost (i : Fin m) : (3 : ℝ≥0∞) ≤ dist (G m) unitW {a,b} (leaf i) t := by
  have L : ∀ x y : Node m, x ∉ ({a,b} : Finset _) → y ∉ ({a,b} : Finset _) →
      Adj (G m) x y → baseLevel y ≤ baseLevel x + 1 := by
    intro x y hx hy edge
    obtain ⟨j,_,eq⟩ := mem_image.mp edge.2
    change s((ends j).1,(ends j).2) = s(x,y) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      cases j <;> simp [ends,baseLevel] at hx hy ⊢
  have lip : ∀ x y : Node m, x ∉ ({a,b} : Finset _) → y ∉ ({a,b} : Finset _) →
      Adj (G m) x y → (baseLevel y : ℝ≥0∞) ≤ baseLevel x + unitW x y := by
    intro x y hx hy e
    rw [unitW]
    exact_mod_cast L x y hx hy e
  simpa [baseLevel] using potential (G m) unitW {a,b} baseLevel lip (x := leaf i) (y := t) rfl

theorem sp_lipschitz (hx : x ∉ ({a,b} : Finset _)) (hy : y ∉ ({a,b} : Finset _))
    (mem : s(x,y) ∈ priorEdges c test) : height c y ≤ height c x + 1 := by
  obtain ⟨j,takeJ,lt,eq⟩ := prior_iff.mp mem
  have step : ∀ x y, ends j = (x,y) → x ∉ ({a,b} : Finset _) → y ∉ ({a,b} : Finset _) →
      height c y ≤ height c x + 1 ∧ height c x ≤ height c y + 1 := by
    rintro x y h nx ny
    rw [Prod.ext_iff] at h
    obtain ⟨rfl,rfl⟩ := h
    cases j <;> simp [ends,height,time,take,success] at lt nx ny takeJ ⊢ <;> split <;> omega
  rcases eq with h|h
  · exact (step _ _ h hx hy).1
  exact (step _ _ h hy hx).2

theorem test_far (c : Tape m d) : (5 : ℝ≥0∞) < cost (G m) (H c test) unitW {a,b} u v := by
  have L : ∀ x y, x ∉ ({a,b} : Finset _) → y ∉ ({a,b} : Finset _) →
      Adj (H c test) x y → (height c y : ℝ≥0∞) ≤ height c x + dist (G m) unitW {a,b} x y := by
    intro x y hx hy e
    rcases classify e.2 with mem|⟨_,i,hit,eq⟩
    · have one : 1 ≤ dist (G m) unitW {a,b} x y := by
        apply le_dist
        intro t p
        cases p with
        | nil => exact (e.1 rfl).elim
        | cons => exact le_self_add
      exact le_trans (by exact_mod_cast sp_lipschitz hx hy mem) (add_le_add le_rfl one)
    unfold success at hit
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact le_trans (by norm_num [height,hit]) (add_le_add le_rfl (input_cost i))
    exact le_trans (by norm_num [height,hit]) le_self_add
  have six := potential (H c test) _ {a,b} (height c) L (x := u) (y := v) rfl
  exact lt_of_lt_of_le (by norm_num [height]) six

theorem bridge_far (c : Tape m d) :
    (5 : ℝ≥0∞) < cost (G m) (H c bridge) unitW ∅ a b := by
  let f : Node m → ℕ := fun x => if x = b ∨ x = t then 6 else 0
  have L : ∀ x y, x ∉ (∅ : Finset _) → y ∉ (∅ : Finset _) → Adj (H c bridge) x y →
      (f y : ℝ≥0∞) ≤ f x + dist (G m) unitW ∅ x y := by
    intro x y _ _ e
    apply le_trans _ le_self_add
    rcases classify e.2 with mem|⟨lt,_⟩
    · obtain ⟨j,_,lt,eq⟩ := prior_iff.mp mem
      cases j <;> simp [time,ends] at lt eq <;> unfold f <;> grind
    simp [time] at lt
  have six := potential (H c bridge) _ ∅ f L (x := a) (y := b) (by simp [f])
  exact lt_of_lt_of_le (by norm_num [f]) six

end
end VFTEmulators.Online
