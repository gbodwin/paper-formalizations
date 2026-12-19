import OnlineReachabilityPreservers.ShoreAuxiliary

/-! Disjoint auxiliary paths along a chain. A single longest witness
at each position also supplies every shorter length there. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset
variable {V K : Type} [DecidableEq K] {E : V → V → Finset K → Prop}
    {q : ℕ} {x : V} {S : Finset K} {i : K}

def Fresh (E : V → V → Finset K → Prop) : ℕ → V → Finset K → Prop
  | 0, _, S => S = ∅
  | d+1, x, S => ∃ y A B, E x y A ∧ Fresh E d y B ∧ Disjoint A B ∧ S = A ∪ B

theorem Fresh.take (path : Fresh E q x S) {d : ℕ} (le : d ≤ q) :
    ∃ T ⊆ S, Fresh E d x T := by
  induction d generalizing q x S with
  | zero => exact ⟨∅,empty_subset _,rfl⟩
  | succ d ih =>
    cases q with
    | zero => omega
    | succ q =>
      obtain ⟨y,A,B,step,tail,apart,rfl⟩ := path
      obtain ⟨T,sub,short⟩ := ih tail (Nat.le_of_succ_le_succ le)
      exact ⟨A ∪ T,union_subset_union (subset_refl _) sub,y,A,T,step,short,
        apart.mono_right sub,rfl⟩

theorem Fresh.bounds (path : Fresh E q x S)
    (size : ∀ x y A, E x y A → i ∉ A ∧ A.card ≤ 4) :
    i ∉ S ∧ S.card ≤ 4*q := by
  induction q generalizing x S with
  | zero =>
    have h : S = ∅ := path
    simp [h]
  | succ d ih =>
    obtain ⟨y,A,B,step,tail,_,rfl⟩ := path
    obtain ⟨oa,sa⟩ := size _ _ _ step
    obtain ⟨ob,sb⟩ := ih tail
    exact ⟨fun h => (mem_union.mp h).elim oa ob,(card_union_le ..).trans (by omega)⟩

theorem longest (E : V → V → Finset K → Prop) (q : ℕ) (x : V) (i : K)
    (size : ∀ x y A, E x y A → i ∉ A ∧ A.card ≤ 4) :
    ∃ S : Finset K, i ∉ S ∧ S.card ≤ 4*q ∧
      ∀ d ≤ q, (∃ T, Fresh E d x T) → ∃ T ⊆ S, Fresh E d x T := by
  induction q with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    intro d le _
    have : d = 0 := by omega
    subst d
    exact ⟨∅,subset_refl _,rfl⟩
  | succ q ih =>
    by_cases found : ∃ T, Fresh E (q+1) x T
    · obtain ⟨S,path⟩ := found
      exact ⟨S,(path.bounds size).1,(path.bounds size).2,fun _ le _ => path.take le⟩
    obtain ⟨S,off,small,ok⟩ := ih
    refine ⟨S,off,by omega,?_⟩
    intro d le has
    rcases le.eq_or_lt with eq|lt
    · exact (found (eq ▸ has)).elim
    exact ok d (by omega) has

theorem extend_fresh {D : V → V → Prop} {F : V → Finset K}
    (cover : ∀ y d, d ≤ q → (∃ T, Fresh E d y T) → ∃ T ⊆ F y, Fresh E d y T)
    (move : ∀ x y, D x y → ∃ A, E x y A ∧ Disjoint A (F y))
    {d : ℕ} (small : d ≤ q) (walk : Run D d x) :
    ∃ S, Fresh E d x S := by
  induction d generalizing x with
  | zero => exact ⟨∅,rfl⟩
  | succ d ih =>
    obtain ⟨y,edge,tail⟩ := walk
    obtain ⟨A,h,apart⟩ := move x y edge
    have le : d ≤ q := by omega
    obtain ⟨B,sub,path⟩ := cover y d le (ih le tail)
    exact ⟨A ∪ B,y,A,B,h,path,apart.mono_right sub,rfl⟩

end OnlineReachabilityPreservers.Shore
