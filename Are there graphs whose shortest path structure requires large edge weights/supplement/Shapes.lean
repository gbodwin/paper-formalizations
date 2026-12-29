import Details
noncomputable section
set_option autoImplicit false
namespace BBW.Extra
theorem topo {V : Type} [Fintype V] {E : V → V → Prop} (h : Acyclic E) :
    ∃ f : V ≃ Fin (Fintype.card V), ∀ ⦃x y⦄, E x y → f x < f y := by
  classical
  obtain ⟨r,_,inc⟩ := ranks h
  let u := Fintype.equivFin V
  let key (x : V) := r x * Fintype.card V + (u x).val
  have lower {x y} (lt : r x < r y) : key x < key y := by
    have m := Nat.mul_le_mul_right (Fintype.card V) lt
    rw [Nat.succ_mul] at m
    unfold key
    have := (u x).isLt
    omega
  have inj : Function.Injective key := by
    intro x y eq
    rcases lt_trichotomy (r x) (r y) with l|l|l
    · exact ((lower l).ne eq).elim
    · unfold key at eq
      rw [l] at eq
      exact u.injective (Fin.ext (Nat.add_left_cancel eq))
    exact ((lower l).ne eq.symm).elim
  let pre (x : V) := Finset.univ.filter fun z => key z < key x
  have mem (x z) : z ∈ pre x ↔ key z < key x := by simp [pre]
  have small (x) : (pre x).card < Fintype.card V := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    exact ⟨Finset.subset_univ _, fun sub => (lt_irrefl _) ((mem x x).mp (sub (Finset.mem_univ x)))⟩
  let f (x) : Fin (Fintype.card V) := ⟨(pre x).card,small x⟩
  have up {x y} (l : key x < key y) : f x < f y := by
    apply Finset.card_lt_card
    exact ⟨fun z hz => (mem y z).mpr (((mem x z).mp hz).trans l),
      fun sub => (lt_irrefl _) ((mem x x).mp (sub ((mem y x).mpr l)))⟩
  have fi : Function.Injective f := by
    intro x y e
    rcases lt_trichotomy (key x) (key y) with l|l|l
    · exact ((up l).ne e).elim
    · exact inj l
    · exact ((up l).ne e.symm).elim
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fi,by simp⟩),fun _ _ e => up (lower (inc e))⟩

namespace Pent
open Cycles Cycles.Undirected
abbrev R := pent.r
abbrev B := pent.r.symm
abbrev L := Fin 5
theorem forward (a b : L) (n : Near (R a) b) (ne : a ≠ b) : b = R (R a) := by
  revert a b; unfold Near; decide
theorem backward (a b : L) (n : Near (B a) b) (ne : a ≠ b) : b = B (B a) := by
  revert a b; unfold Near; decide
theorem turn (a : L) : B (B (B a)) = R (R a) := by revert a; decide

theorem paths (a : L) (p : Path Near a (R (R a))) :
    p.val.nodes = [a,R a,R (R a)] ∨ p.val.nodes = [a,B a,B (B a),R (R a)] := by
  obtain ⟨p,nd⟩ := p
  obtain ⟨b,e,t,rfl⟩ := p.start (pent.move2 a)
  have nb : b ≠ R (R a) := fun l => noChord a (l ▸ e)
  obtain ⟨c,f,q,rfl⟩ := t.start nb
  have nc : a ≠ c := fun l =>
    (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (l.symm ▸ q.head_mem))
  have ndq := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have dich : b = R a ∨ b = B a := by
    rcases e with l|l
    · exact Or.inl l.symm
    · exact Or.inr ((pent.r.eq_symm_apply).mpr l)
  rcases dich with l|l
  · subst b
    have eq := forward a c f nc
    subst c
    have t := q.loop ndq
    subst q
    exact Or.inl rfl
  subst b
  have eq := backward a c f nc
  subst c
  obtain ⟨z,g,s,rfl⟩ := q.start ((show ∀ i : L, B (B i) ≠ R (R i) by decide) a)
  have nz : B a ≠ z := fun l =>
    (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      (List.mem_cons_of_mem _ (l.symm ▸ s.head_mem))
  have eqz := (backward (B a) z g nz).trans (turn a)
  subst z
  have t := s.loop (List.nodup_cons.mp ndq).2
  subst s
  exact Or.inr rfl

theorem existsBoth (a : L) :
    ∃ p q : Path Near a (R (R a)), p ≠ q ∧
      p.val.nodes = [a,R a,R (R a)] ∧ q.val.nodes = [a,B a,B (B a),R (R a)] := by
  have e1 : Near a (B a) := Or.inr (pent.r.apply_symm_apply _)
  have e2 : Near (B a) (B (B a)) := Or.inr (pent.r.apply_symm_apply _)
  have e3 : Near (B (B a)) (R (R a)) := by revert a; unfold Near; decide
  let p : Walk Near a (R (R a)) := .cons (y := R a) (Or.inl rfl) (.cons (Or.inl rfl) (.nil _))
  let q : Walk Near a (R (R a)) := .cons e1 (.cons e2 (.cons e3 (.nil _)))
  have np : p.nodes.Nodup := (show ∀ v : L, [v,R v,R (R v)].Nodup by decide) a
  have nq : q.nodes.Nodup := (show ∀ v : L, [v,B v,B (B v),R (R v)].Nodup by decide) a
  refine ⟨⟨p,np⟩,⟨q,nq⟩,?_,rfl,rfl⟩
  intro e
  have eq := congrArg (fun u => u.val.nodes.length) e
  exact absurd (show 3 = 4 from eq) (by decide)
end Pent
end BBW.Extra
namespace BBW.Grid
variable {L : ℕ} {x y : V L}
def word (vertical : Bool) : {u v : V L} → Walk E u v → List Bool
  | _,_,.nil _ => []
  | u,_,.cons (y := z) _ q =>
      (if u.1 = z.1 then !vertical else vertical) :: word vertical q
def ticks : List Bool → ℕ
  | [] => 0
  | true :: l => 1 + ticks l
  | false :: l => ticks l

theorem counts (p : Walk E x y) :
    ticks (word true p) = x.1.val - y.1.val ∧ ticks (word false p) = y.2.val - x.2.val := by
  induction p with
  | nil => simp [ticks,word]
  | @cons a b c e q ih =>
    obtain ⟨lo,hi⟩ := mono q
    rcases e with ⟨h,f⟩|⟨h,f⟩
    · have ne : a.1 ≠ b.1 := by intro eq; rw [eq] at h; omega
      simp [word,ne,ticks,ih,f]; omega
    · simp [word,h,ticks,ih]; omega

theorem none (l : List Bool) (h : ticks l = 0) : l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rw [List.length_cons,List.replicate_succ,← ih h]
    · simp [ticks] at h

theorem one (l : List Bool) (h : ticks l = 1) :
    ∃ m n, l = List.replicate m false ++ true :: List.replicate n false := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    cases b
    · obtain ⟨m,n,eq⟩ := ih h
      exact ⟨m+1,n,by rw [List.replicate_succ,eq]; rfl⟩
    · have eq : ticks l = 0 := by simp [ticks] at h; exact h
      exact ⟨0,l.length,congrArg (List.cons true) (none l eq)⟩

theorem stripsShape (p : Walk E x y) (v : Bool)
    (h : if v then x.1.val = y.1.val + 1 else y.2.val = x.2.val + 1) :
    ∃ m n, word v p = List.replicate m false ++ true :: List.replicate n false := by
  apply one
  cases v <;> simp [counts] at * <;> omega
end BBW.Grid
