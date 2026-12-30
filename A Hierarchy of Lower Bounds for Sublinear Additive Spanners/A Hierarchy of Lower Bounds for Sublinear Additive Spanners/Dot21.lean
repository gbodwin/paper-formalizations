import Census27
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype
abbrev Starts := Fin F.modulus × Label F
def dot (z : Fin l × Starts F) :=
  (z.1,z.2.1,plus F z.2.1 z.2.2)
def ports21 (z : Starts F) := (z.1,atTime F z.1 z.2 l)
def dotPath (z : Starts F) (j : Fin l) :=
  (j,atTime F z.1 z.2 j.val,atTime F z.1 z.2 (j.val+1))

theorem dotInj (hl : 2≤l) : Function.Injective (dot F) := by
  rintro ⟨j,x,a⟩ ⟨i,y,b⟩ e
  simp only [dot,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,g⟩ := e
  obtain rfl := letter F hl g
  rfl

theorem singlePartition (hl : 2≤l) (j : Fin l) (x y : Fin F.modulus) :
    ((j,x,y) ∈ Finset.univ.image (dot F)) ↔ ∃! z, dotPath F z j=(j,x,y) := by
  constructor
  · intro m
    obtain ⟨⟨i,v,a⟩,_,e⟩ := Finset.mem_image.mp m
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e
    have f : Function.Injective (fun u => atTime F u a i.val) :=
      fun _ _ h => recover F h
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective f v
    change atTime F u a i.val=v at hu
    refine ⟨(u,a),by simp [dotPath,Unequal.advance,hu],?_⟩
    rintro ⟨w,b⟩ r
    simp only [dotPath,Unequal.advance,Prod.mk.injEq,true_and] at r
    obtain ⟨mm,n⟩ := r
    rw [mm] at n
    have bb : b=a := letter F hl n
    subst b
    exact Prod.ext (recover F (mm.trans hu.symm)) rfl
  rintro ⟨z,h,_⟩
  rw [← h]
  exact Finset.mem_image.mpr ⟨(j,atTime F z.1 z.2 j.val,z.2),Finset.mem_univ _,
    by simp [dot,dotPath,Unequal.advance]⟩

theorem dotCounts (hl : 2≤l) :
    card (Fin (l+1) × Fin F.modulus)=(l+1)*F.modulus ∧
    (Finset.univ.image (ports21 F)).card=F.modulus*card (Label F) ∧
    (Finset.univ.image (dot F)).card=l*(F.modulus*card (Label F)) := by
  have e : Function.Injective (ports21 F) := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨rfl,g⟩ := Prod.mk.inj h
    exact Prod.ext rfl (distinguish F (by omega) _ g)
  rw [Finset.card_image_of_injective _ e,Finset.card_image_of_injective _ (dotInj F hl)]
  simp [Starts]

theorem letterBound (hl : 2≤l) : 2*card (Label F) ≤ F.modulus := by
  let f := fun a : Label F => (⟨a.val.val-1,by
    have := F.positive _ a.property
    have g := (Nat.mul_le_mul_right a.val.val hl).trans (F.bound _ a.property)
    omega⟩ : Fin (F.modulus/2))
  have m : Function.Injective f := by
    intro a b h
    have g : a.val.val-1=b.val.val-1 := congrArg Fin.val h
    have := F.positive _ a.property
    have := F.positive _ b.property
    exact Subtype.ext (Fin.ext (by omega))
  have := card_le_of_injective _ m
  rw [card_fin] at this;omega

end Tower
end
