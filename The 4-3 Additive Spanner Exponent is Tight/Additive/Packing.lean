import Additive.Routes
namespace AdditiveLB
open SimpleGraph Base
variable {V P : Type} {k : ℕ} (B : Base V P k)
abbrev Outer (V : Type) := Bool × V × V

def packed : SimpleGraph (Outer V) where
  Adj x y := ∃ a : Arc V P k,
    (x = origin B a ∧ y = dest B a) ∨ (y = origin B a ∧ x = dest B a)
  symm := ⟨by rintro _ _ ⟨a,h⟩; exact ⟨a,h.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨a,e⟩
    have t := congrArg Prod.fst (show origin B a = dest B a by
      rcases e with ⟨rfl,h⟩|⟨rfl,h⟩ <;> exact h)
    cases h : a.1 <;> simp [origin,dest,h] at t⟩

variable (r : P × P)

def rho (i : ℕ) : Outer V :=
  (decide (i%2 = 1), B.pos r.1 ((i+1)/2), B.pos r.2 (i/2))

theorem arc_step (i : ℕ) (hi : i < 2*k) :
    ∃ a, origin B a = rho B r i ∧ dest B a = rho B r (i+1) ∧ hit a r := by
  obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' i
  · refine ⟨X B r ⟨j,by omega⟩,?_,?_,rfl⟩ <;>
      simp [origin,dest,X,rho,show (2*j)%2 = 0 by omega,show (2*j+1)%2 = 1 by omega,
        show (2*j+1)/2 = j by omega,show (2*j+1+1)/2 = j+1 by omega]
  · refine ⟨Y B r ⟨j,by omega⟩,?_,?_,rfl⟩ <;>
      simp [origin,dest,Y,rho,show (2*j+1)%2 = 1 by omega,
        show (2*j+1+1)%2 = 0 by omega,show (2*j+1)/2 = j by omega,
        show (2*j+1+1)/2 = j+1 by omega,show (2*j+1+1+1)/2 = j+1 by omega]

theorem advances (a : Arc V P k) :
    fixed B r (dest B a) ≤ fixed B r (origin B a) + (radius k+2) ∧
    fixed B r (origin B a) < fixed B r (dest B a) + (radius k+2) ∧
    (fixed B r (origin B a) + (radius k+2) ≤ fixed B r (dest B a) → hit a r) := by
  obtain ⟨h,q,i,v⟩ := a
  cases h <;> simp only [fixed,origin,dest,hit,Bool.false_eq_true,↓reduceIte]
  · obtain ⟨u,w⟩ := delta B r.1 q i i.isLt
    have := B.reverse r.1 q i i.isLt
    exact ⟨by omega,by omega,fun _ ↦ w (by omega)⟩
  · obtain ⟨u,w⟩ := delta B r.2 q i i.isLt
    have := B.reverse r.2 q i i.isLt
    exact ⟨by omega,by omega,fun _ ↦ w (by omega)⟩

theorem hits_equal (a b : Arc V P k) (e : origin B a = origin B b)
    (ha : hit a r) (hb : hit b r) : a = b := by
  obtain ⟨h,p,i,v⟩ := a
  obtain ⟨g,q,j,u⟩ := b
  cases h <;> cases g <;> simp [origin,hit] at e ha hb ⊢ <;> subst p <;> subst q
  · obtain ⟨t,rfl⟩ := e
    have w := congrArg (B.rank r.1) t
    rw [B.rank_eq _ _ i.isLt.le,B.rank_eq _ _ j.isLt.le] at w
    simp [Fin.ext w]
  · obtain ⟨rfl,t⟩ := e
    have w := congrArg (B.rank r.2) t
    rw [B.rank_eq _ _ i.isLt.le,B.rank_eq _ _ j.isLt.le] at w
    simp [Fin.ext w]

theorem packed_route (hk : 0 < k) :
    Route (packed B) (fixed B r) (radius k+2) (rho B r) (2*k) where
  pos := by omega
  step i hi := by
    obtain ⟨a,h,t,_⟩ := arc_step B r i hi
    exact ⟨a,Or.inl ⟨h.symm,t.symm⟩⟩
  rise i hi := by
    simp only [fixed,rho]
    rw [B.level_pos _ _ (by omega) hk,B.level_pos _ _ (by omega) hk,← Nat.mul_add,
      show (i+1)/2+i/2 = i by omega,Nat.mul_comm]
  bound := by
    rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (advances B r a).1
    · exact (advances B r a).2.1.le
  only := by
    rintro i hi y ⟨a,⟨e,rfl⟩|⟨rfl,e⟩⟩ l <;> rw [e] at l
    · obtain ⟨b,u,t,h⟩ := arc_step B r i hi
      rw [hits_equal B r a b (e.symm.trans u.symm) ((advances B r a).2.2 l) h,t]
    · exact absurd l (advances B r a).2.1.not_ge

end AdditiveLB
