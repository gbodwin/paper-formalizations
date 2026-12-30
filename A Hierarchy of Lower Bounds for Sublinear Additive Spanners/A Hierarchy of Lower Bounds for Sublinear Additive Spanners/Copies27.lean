import Visits23
import Scale22
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype
def Blocks (E : V → V → Prop) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (x y : I → V), card I=n ∧
    (∀ i, x i≠y i ∧ E (x i) (y i)) ∧ Function.Injective (fun i => s(x i,y i))

theorem starting (X : Type) [Fintype X] :
    Blocks (allEdges (complete X)) (card X * card X) := by
  refine ⟨X × X,inferInstance,fun i => (false,i.1),fun i => (true,i.2),card_prod _ _,
    fun i => ⟨by simp,Or.inl ⟨rfl,rfl,trivial⟩⟩,?_⟩
  intro i j e
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,_⟩
  · exact Prod.ext (Prod.mk.inj a).2 (Prod.mk.inj b).2
  simp at a

theorem replicate {E : V → V → Prop} (b : Blocks E d) (t : ℕ) :
    Blocks (track F J P t E) ((2*l-1)*(F.modulus*J.modulus*d)) := by
  obtain ⟨I,c,x,y,rfl,g,w⟩ := b
  let f := fun (z : Fin (2*l-1) × Site F J × I) (u : I → V) =>
    put F J t (z.1.val+1) z.2.1 (u z.2.2)
  refine ⟨Fin (2*l-1) × Site F J × I,inferInstance,fun z => f z x,fun z => f z y,
    by simp [Site,mul_assoc],?_,?_⟩
  · rintro ⟨i,a,j⟩
    exact ⟨fun h => (g j).1 (putEq F J (Nat.succ_pos i.val) (by omega) h).2.2,
      Or.inl (.inner (Nat.succ_pos i.val) (by omega) (g j).2)⟩
  rintro ⟨i,a,j⟩ ⟨k,b,m⟩ e
  rcases Sym2.eq_iff.mp e with ⟨p,q⟩|⟨p,q⟩
  all_goals
    obtain ⟨u,v,s⟩ := putEq F J (Nat.succ_pos i.val) (by omega) p
    have r := (putEq F J (Nat.succ_pos i.val) (by omega) q).2.2
    refine Prod.ext (Fin.ext (Nat.succ.inj u)) (Prod.ext v (w (Sym2.eq_iff.mpr ?_)))
    first | exact Or.inl ⟨s,r⟩ | exact Or.inr ⟨s,r⟩

theorem countEdges [Fintype V] {E : V → V → Prop} (b : Blocks E d) :
    d ≤ (Finset.univ.filter (fun e : Sym2 V => ∃ x y, x≠y ∧ E x y ∧ e=s(x,y))).card := by
  obtain ⟨I,c,x,y,rfl,g,w⟩ := b
  rw [← Finset.card_univ,← Finset.card_image_of_injective _ w]
  apply Finset.card_le_card
  intro z h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,_,(g i).1,(g i).2,rfl⟩

end Tower
end
