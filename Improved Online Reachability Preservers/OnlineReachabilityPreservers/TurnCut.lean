import OnlineReachabilityPreservers.TurnExtreme

/-! Two incidence cuts enforce both directions on every triangle edge. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows kept : I → List V} {t : ℕ}

def BothTurns (rows : I → List V) (t : ℕ) (i : I) (x y : V) : Prop :=
  ExtendTurn rows t false i y x ∧ ExtendTurn rows t true i x y

theorem Side.lift {rev : Bool} {i : I} {x y : V} (s : Side kept rev i x y)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    Side rows rev i x y := by
  cases rev <;> exact listBefore_of_sublist (ss i) (sub i) s

theorem turn_cut [DecidableEq I] [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (t : ℕ) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*(2*(t+1)))^2 * ∑ i, (kept i).length ∧
      ∀ ⦃i j k x y z⦄, i ≠ j → i ≠ k → j ≠ k →
        Before kept i x y → Before kept j y z → Before kept k z x → BothTurns rows t i x y := by
  classical
  choose R S off away size cap block using fun i x rev => one_side rows i x t rev
  let B (a : I × V) := R a.1 a.2 false ∪ R a.1 a.2 true
  let C (a : I × V) := S a.1 a.2 false ∪ S a.1 a.2 true
  have pos : 0 < 2*(t+1) := by omega
  obtain ⟨mid,part,first,dead⟩ := cut_incidence Prod.fst ss pos B
    (fun a => by simp [B,off]) (fun a => (card_union_le ..).trans
      ((Nat.add_le_add (size _ _ _) (size _ _ _)).trans (by omega)))
  obtain ⟨out,inside,second,avoid⟩ := cut_incidence Prod.snd
    (fun i => (part i).nodup (ss i)) pos C (fun a => by simp [C,away])
    (fun a => (card_union_le ..).trans ((Nat.add_le_add (cap _ _ _) (cap _ _ _)).trans (by omega)))
  have sub (i) := (inside i).trans (part i)
  refine ⟨out,sub,?_,?_⟩
  · rw [sq,mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ second)
  have side {i j k x y z} (rev : Bool) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
      (yx : Side out rev i y x) (xz : Side out rev j x z) (zy : Side out rev k z y) :
      ExtendTurn rows t rev i x y := by
    have active := yx.to_line.2.1
    have row {l w} (h : w ∈ out l) : l ∉ R i x rev := by
      intro bad
      apply dead i x ((inside i).subset active) l w ((inside l).subset h)
      cases rev
      · exact mem_union_left _ bad
      exact mem_union_right _ bad
    have vertex {l w} (h : w ∈ out l) : w ∉ S i x rev := by
      intro bad
      apply avoid i x active l w h
      cases rev
      · exact mem_union_left _ bad
      exact mem_union_right _ bad
    exact block i x rev jk ji ki (yx.lift ss sub) (xz.lift ss sub) (zy.lift ss sub)
      (row xz.to_line.1) (row zy.to_line.1) (vertex zy.to_line.1) (vertex yx.to_line.1)
  intro i j k x y z ij ik jk xy yz zx
  exact ⟨side false ij.symm ik.symm jk xy yz zx,side true ik.symm ij.symm jk.symm xy zx yz⟩

end OnlineReachabilityPreservers.Detour
