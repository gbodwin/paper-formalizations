import SubsetFT.BlockPrice
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

def Scope (F : Plan n A) (W X S : Hit.V n) (P : Fin n → Fin n → Prop) :=
  ∀ x, x ∈ X → ∀ t, t ∈ S → P x t → F.Can x t W ∨ (∀ a, F.cheap x W a)

def Handles (F : Plan n A) (X S : Hit.V n) (P : Fin n → Fin n → Prop) (Z : Edges n) :=
  ∀ x, x ∈ X → ∀ t, t ∈ S → P x t → F.goal x t Z

theorem prepare {x t : Fin n}
    (h : P x t → F.Can x t W ∨ (∀ a, F.cheap x W a)) :
    F.ReadyAt W x t (fun Z => P x t → F.goal x t Z) := by
  by_cases p : P x t
  · have ok : F.ReadyAt W x t (F.goal x t) := by
      rcases h p with (free|⟨xt,tr⟩)|loc
      · exact ⟨[],by simp,.inl free⟩
      · exact ready xt tr (by simp) (fun _ _ l => l)
      rcases initialTrip F x t (fun _ _ => True) (by simp) with free|⟨xt,Z,l,tr⟩
      · exact ⟨[],by simp,.inl free⟩
      exact ready xt tr l (fun _ _ _ => loc _)
    obtain ⟨Z,l,free|⟨xt,u,v,b,q,k,r⟩⟩ := ok
    · exact ⟨Z,l,.inl (fun _ => free)⟩
    exact ⟨Z,l,.inr ⟨xt,u,v,b,q,k,fun U w _ => r U w⟩⟩
  exact ⟨[],by simp,.inl (fun a => False.elim (p a))⟩

/-- One instance of the path-pair bound, with its actual common deleted set.
If there are more terminals than faults, paying one tree per fault also fits. -/
theorem oneCut (scope : Scope F W X S P) (fit : X.length ≤ W.length)
    (cutSet : Fin n → Prop)
    (valid : ∀ x, x ∈ X → ∀ t, t ∈ S → F.anc x t → cutSet x ∧
      ∀ v, F.anc x v → ¬F.anc v t → ¬cutSet v) :
    ∃ Z, Z.length ≤ rate W.length (X.length*S.length) ∧ Handles F X S P Z := by
  let m := X.length*S.length
  by_cases pm : 0 < m
  · by_cases sl : S.length ≤ X.length
    · have pd : 0 < m.sqrt := by
        have h := Nat.lt_succ_sqrt m
        cases e : m.sqrt with
        | zero => rw [e] at h; omega
        | succ _ => omega
      let E := cross X S
      let f := fun i : Fin n × Fin n => fun Z => P i.1 i.2 → F.goal i.1 i.2 Z
      obtain ⟨Z,l,ok⟩ := share W (fun _ => W) (fun _ => W) (fun _ => W.length) E [()]
        (fun _ => avoid F.G cutSet) f m.sqrt pd (w := F.w) (fun _ _ _ e => F.pos e.1)
        (fun _ _ _ h => ⟨h,fun _ b => b,Nat.le_refl _⟩) (by
          rintro ⟨x,t⟩ h
          obtain ⟨hx,ht⟩ := cross_mem.mp h
          exact ⟨(),List.mem_cons_self,serve (prepare (scope x hx t ht))
            (fun _ _ sub a b => growGoal sub (a b)) _ (valid x hx t ht)⟩)
      refine ⟨Z,price pm (Nat.mul_le_mul fit (Nat.le_trans sl fit)) ?_,?_⟩
      · have z : E.length = m := cross_len _ _
        have b := sumBound E (fun _ => W.length) W.length (fun _ _ => Nat.le_refl _)
        simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,z] at l b
        exact Nat.le_trans l (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul_left 2 b)) (Nat.le_refl _))
      intro x hx t ht a
      obtain ⟨U,sub,r⟩ := ok (x,t) (cross_mem.mpr ⟨hx,ht⟩)
      exact growGoal sub (r a)
    obtain ⟨Z,l,h⟩ := F.fallback W X S P scope
    have lm : X.length ≤ m.sqrt := by
      have g := Nat.lt_succ_sqrt m
      have z : X.length*X.length ≤ m := Nat.mul_le_mul_left _ (Nat.le_of_not_ge sl)
      exact Nat.le_of_not_gt fun a => Nat.not_le_of_gt g
        (Nat.le_trans (Nat.mul_self_le_mul_self_iff.mpr a) z)
    refine ⟨Z,Nat.le_trans l ?_,h⟩
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega : W.length ≤ 15*W.length) lm
  refine ⟨[],Nat.zero_le _,?_⟩
  intro x hx t ht
  exact False.elim (pm (Nat.mul_pos (List.length_pos_of_mem hx) (List.length_pos_of_mem ht)))
end SubsetFT.Costs
