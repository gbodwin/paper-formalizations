import SubsetFT.ExactGroups
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

variable {y z : Fin n}

/-- Divisible case of lines 725–785. Count groups from z back towards y.
A fault at a shared endpoint is charged to the earlier block in root order.
Empty and coincident cuts cause no duplication. -/
theorem printed {a : Nat} (pk : 0 < K) (eq : S.length = a*K)
    (yz : F.anc y z) (full : ∀ v, v ∈ X ↔ F.anc y v ∧ F.anc v z)
    (nx : X.Nodup) (localS : ∀ t, t ∈ S → F.anc y t)
    (scope : Scope F W X S P) (fit : X.length ≤ W.length) :
    ∃ T, T.Perm S ∧ Ordered F X T ∧
      (∀ q, 0 < q → q ≤ a →
        let group := (T.drop (T.length-q*K)).take K
        group.length = K ∧ ∃ w, w ∈ X ∧
        (∀ t, t ∈ group → F.anc w t) ∧
        (∀ v, F.anc v z → (∀ t, t ∈ group → F.anc v t) → F.anc v w) ∧
        ∀ x, x ∈ X → (q ≤ band F.anc T K x ↔ F.anc x w)) ∧
      ∃ U V : Edges n, Charges (a+1) K W.length S.length X.length U.length V.length ∧
        Handles F X S P (U ++ V) := by
  have chain : Chain F X := fun x hx v hv =>
    ((full x).mp hx).2.compare ((full v).mp hv).2
  obtain ⟨T,perm,sorted⟩ := order F chain nx S
  have len := perm.length_eq
  refine ⟨T,perm,sorted,?_,?_⟩
  · intro q pq qa group
    have m : q*K ≤ T.length := by rw [len,eq];exact Nat.mul_le_mul_right _ qa
    have k : K ≤ q*K := by simpa using Nat.mul_le_mul_right K (show 1 ≤ q from pq)
    refine ⟨?_,boundary sorted yz full (fun t ht => localS t (perm.mem_iff.mp ht))
      pk (Nat.mul_pos pq pk) m⟩
    unfold group
    rw [List.length_take,List.length_drop]
    omega
  have s : Scope F W X T P := fun x hx t ht => scope x hx t (perm.mem_iff.mp ht)
  have lim : T.length < (a+1)*K := by rw [len,eq,Nat.succ_mul];omega
  obtain ⟨U,V,h,g⟩ := combine pk lim (fun q => sortedCase sorted pk q s fit)
  rw [len] at h
  exact ⟨U,V,h,fun x hx t ht => g x hx t (perm.mem_iff.mpr ht)⟩
end SubsetFT.Costs
