import PhysicalQueue
namespace ShortcutRAM.Dense
open Pre E Cmd Cache
variable {c : Config} {m : Mem}

theorem dim_loop (r : ℕ) (body : E → Cmd) (P : ℕ → Mem → Prop)
    (base : P 0 m)
    (step : ∀ i < dim c, ∀ s, P i s →
      P (i+1) (act c (body (ShortcutRAM.r r)) (setReg c s r i))) :
    P (dim c) (act c (doFor r 4 nodes body) m) := by
  have le : dim c ≤ 4*(c.n+1) := by unfold dim;omega
  simp only [doFor,act,Cmd.run,dim_eval,Nat.min_eq_right le]
  suffices ∀ j ≤ dim c, P j (times c r ((body (ShortcutRAM.r r)).run c) m j).1 from this _ le_rfl
  intro j
  induction j with
  | zero => exact fun _ => base
  | succ j ih => exact fun hj => step j hj _ (ih (by omega))

def amount (c : Config) (m : Mem) (x y : Node c) := word c (rd m 7 (addr c x y))

def Candidate (c : Config) (m : Mem) (x : Node c) (i j : ℕ) :=
  ((∀ y, loc y < i → amount c m x y = 0) ∧ j = dim c) ∨
    (∃ y, loc y < i ∧ amount c m x y ≠ 0 ∧ j = loc y ∧
      ∀ z, loc z < i → amount c m x z ≠ 0 → loc z ≤ j)

theorem loc_fits (c : Config) (x : Node c) :
    loc x ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
  have := loc_lt x;omega

theorem chosen_last (hn : 8 ≤ c.n) (x : Node c) (e7 : register m 7 = loc x) :
    Candidate c m x (dim c) (register (act c chooseLast m) 8) := by
  let I (i : ℕ) (t : Mem) := register t 7 = loc x ∧ (∀ j, rd t 7 j = rd m 7 j) ∧
    Candidate c m x i (register t 8)
  suffices I (dim c) (act c chooseLast m) from this.2.2
  have h := space c
  rw [chooseLast,seq_act,put_act h (by decide),dim_eval]
  apply dim_loop 5 (fun y => guard (amt (r 7) y) (put 8 y)) I
  · refine ⟨(get_other h (by decide) (by decide)).trans e7,
      fun _ => read_other (by decide : 0%256 ≠ 7%256),Or.inl ⟨by simp,?_⟩⟩
    exact set_get h (by decide) (by unfold dim;omega)
  intro i hi t prev
  obtain ⟨y,ey⟩ := loc_all c ⟨i,hi⟩
  change loc y = i at ey
  subst i
  let z := setReg c t 5 (loc y)
  have y7 : register z 7 = loc x := (get_other h (by decide) (by decide)).trans prev.1
  have regs : ∀ j, rd z 7 j = rd m 7 j := fun j =>
    (read_other (by decide : 0%256 ≠ 7%256)).trans (prev.2.1 j)
  have z8 : register z 8 = register t 8 := get_other h (by decide) (by decide)
  have a := (reg_eval h (by decide) (by rw [y7];exact loc_fits c x)).trans y7
  have b : (r 5).eval c z = loc y :=
    (reg_eval h (by decide) (by unfold z; rw [set_get h (by decide) (loc_fits c y)];exact loc_fits c y)).trans
    (set_get h (by decide) (loc_fits c y))
  have test : (amt (r 7) (r 5)).eval c z = amount c m x y := by
    rw [amt,E.eval,arc_eval (x:=x) (y:=y) hn a b,regs];rfl
  rw [guard_act,test]
  split
  · rename_i zero
    have less (u : Node c) (le : loc u < loc y + 1) (nz : amount c m x u ≠ 0) :
        loc u < loc y := by
      have ne : loc u ≠ loc y := fun he => nz (loc_inj he ▸ zero)
      omega
    refine ⟨y7,regs,?_⟩
    rw [z8]
    rcases prev.2.2 with ⟨p,q⟩|⟨u,l,nz,eq,high⟩
    · exact Or.inl ⟨fun u le => by by_contra ne;exact ne (p u (less u le ne)),q⟩
    exact Or.inr ⟨u,by omega,nz,eq,fun v le ne => high v (less v le ne) ne⟩
  · rename_i nz
    rw [put_act h (by decide),b]
    refine ⟨(get_other h (by decide) (by decide)).trans y7,
      fun j => (read_other (by decide : 0%256 ≠ 7%256)).trans (regs j),Or.inr ?_⟩
    rw [set_get h (by decide) (loc_fits c y)]
    exact ⟨y,by omega,nz,rfl,fun _ le _ => by omega⟩
end ShortcutRAM.Dense
