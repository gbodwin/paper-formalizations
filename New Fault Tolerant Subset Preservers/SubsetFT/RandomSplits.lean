import SubsetFT.Spacing
namespace SubsetFT.Uniform
open Std Scale
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {n L m a : Nat} {G : Rel n} {w : Cost n A}

/-- One witness set per reachable long query, fixed before drawing. -/
theorem witnesses (pos : Positive G (refineCost w)) (L : Nat) :
    ∃ D : Hit.Family n, Hit.Large D L ∧ D.length ≤ queryCount n ∧
      ∀ R, Hits D R → Splits G w L R := by
  classical
  let I := (Fin n × Fin n) × Fault n
  let long := fun (i : I) (a : Refined A) =>
    Best (cut G i.2) (refineCost w) i.1.1 i.1.2 a ∧ L < a.hops
  let valid := fun i (D : Hit.V n) => D.Nodup ∧ L ≤ D.length ∧
    ∀ a, long i a → ∀ x, x ∈ D → SplitAt (cut G i.2) w i.1.1 i.1.2 a x
  have choose : ∀ i, ∃ o : Option (Hit.V n), (∀ D, o = some D → valid i D) ∧
      (∀ a, long i a → ∃ D, o = some D) := by
    intro i
    by_cases h : ∃ a, long i a
    · obtain ⟨a,ha,la⟩ := h
      rcases interior (fun _ _ e => pos e.1) ha with ⟨_,eq⟩|⟨_,D,nd,len,ok⟩
      · subst a; exact False.elim (Nat.not_lt_zero L la)
      refine ⟨some D,?_,fun _ _ => ⟨D,rfl⟩⟩
      intro D' eq; cases eq
      exact ⟨nd,by omega,fun b hb => by rw [hb.1.unique ha]; exact ok⟩
    · exact ⟨none,fun _ h => by contradiction,fun a ha => False.elim (h ⟨a,ha⟩)⟩
  let F := fun i => Classical.choose (choose i)
  let J := cross (cross (List.finRange n) (List.finRange n)) (faults n)
  have large : Hit.Large (J.filterMap F) L := by
    intro D h
    obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp h
    have hd := (Classical.choose_spec (choose i)).1 D eq
    exact ⟨hd.1,hd.2.1⟩
  have small : (J.filterMap F).length ≤ queryCount n := by
    apply Nat.le_trans (List.length_filterMap_le _ _)
    have len : J.length = queryCount n := by simp [J,queryCount,faults,cross_len]
    exact Nat.le_of_eq len
  refine ⟨_,large,small,?_⟩
  intro R hit
  intro s t f a ha l
  let i : I := ((s,t),f)
  have hi : i ∈ J := cross_mem.mpr ⟨cross_mem.mpr
    ⟨List.mem_finRange _,List.mem_finRange _⟩,allFaults f⟩
  obtain ⟨D,eq⟩ := (Classical.choose_spec (choose i)).2 a ⟨ha,l⟩
  obtain ⟨x,hx,hd⟩ := hit D (List.mem_filterMap.mpr ⟨i,hi,eq⟩)
  exact ⟨x,hx,((Classical.choose_spec (choose i)).1 D eq).2.2 a ⟨ha,l⟩ x hd⟩


/-- Simultaneously hit all preselected path windows and obtain shortest
splits for every long query, including the intact graph. -/
theorem simultaneous (pos : Positive G (refineCost w)) (hn : 0 < n)
    (le : m ≤ n) (P : Hit.Family n) (simple : ∀ p, p ∈ P → p.Nodup)
    (count : P.length ≤ queryCount n) (hl : 0 < L)
    (budget : m = n ∨ ∃ r, n ≤ r*m ∧ rounds n a*r ≤ L) :
    Likely n m (n^a) (fun R => Spaced P L R ∧ Splits G w L R) := by
  obtain ⟨D,g,z,wit⟩ := witnesses pos L
  let F := D ++ P.flatMap (windows L)
  have large : Hit.Large F L := by
    intro X h
    exact (List.mem_append.mp h).elim (g X) (windowLarge simple L X)
  have size : n^a*F.length ≤ 2^rounds n a := by
    unfold F
    rw [List.length_append]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add z
      (Nat.le_trans (windowBudget _ _) (Nat.mul_le_mul_right _ count)))) (capacity n a)
  apply (hit hn le _ large size hl budget).imp
  intro R _ ok
  exact ⟨spacing hl simple (fun X h => ok _ (List.mem_append_right _ h)),
    wit R (fun X h => ok _ (List.mem_append_left _ h))⟩

/-- Arbitrarily high fixed polynomial confidence, with a logarithmic
number of rounds for fixed exponent. -/
theorem logCost (n a : Nat) : rounds n a ≤ height n*(a+8) := by
  have h : n+1 ≤ 2^height n := Nat.lt_log2_self
  have c : queryCount n < 2^(7*height n) := by
    let x := 2^height n
    have hx : n < x := h
    have big : 2 ≤ x := by
      unfold x height
      rw [Nat.pow_succ]
      have : 0 < 2^n.log2 := Nat.pow_pos (by decide)
      omega
    have sq : n*n < x*x := Nat.mul_self_lt_mul_self hx
    have y : n < x*x := Nat.lt_of_lt_of_le hx (by
      simpa using Nat.mul_le_mul_left x (show 1 ≤ x by omega))
    have z : x*x*4 ≤ x*x*(x*x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul big big)
    have v : n+(n*n+n*n)+1 < x*x*(x*x) := by omega
    have q := Nat.mul_lt_mul_of_lt_of_le sq (Nat.le_of_lt v) (by omega)
    rw [Nat.mul_comm 7,Nat.pow_mul]
    change queryCount n < x^7
    apply Nat.lt_of_lt_of_le q
    calc
      x*x*(x*x*(x*x)) = x^6 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
      _ ≤ x^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have le : depth n ≤ 7*height n := by
    unfold depth
    by_cases p : queryCount n = 0
    · rw [p]; unfold height; simp; omega
    have k := Nat.log2_lt (n := queryCount n) (k := 7*height n)
    exact (k p).mpr c
  rw [rounds,Nat.mul_add (height n) a 8,Nat.mul_succ (height n) a]
  omega
end SubsetFT.Uniform
