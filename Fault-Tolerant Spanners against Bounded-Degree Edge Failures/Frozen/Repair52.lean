prelude
import Uniform51
namespace Repair52
open JointCover Host Fabric
variable {V E A : Type} [DecidableEq E] [DecidableEq V]
  {phys : E → V × V} {g : A → V × V} {G S input K : List E} {vs : List V}
  {h k m W : Nat} {D : List A}

def Pay (phys : E → V × V) (G S : List E) (vs : List V) (h k m W : Nat) :=
  S ⊆ G ∧ (avoid G S).length < G.length ∧
    S.length*m^k ≤ (potential phys G vs h m k -
      potential phys (avoid G S) vs h m k)*tax h k m W

omit [DecidableEq V] in
theorem progress (hn : 0<S.length) (sub : S ⊆ G) : (avoid G S).length < G.length := by
  have t : (avoid G S).Sublist G := List.filter_sublist
  apply Nat.lt_of_le_of_ne t.length_le
  intro e
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos hn
  have hm : a ∈ avoid G S := by rw [t.eq_of_length e];exact sub ha
  exact (avoid_iff.mp hm).2 ha

theorem pay (hv : ∀ v, v ∈ vs) (hm : 0<m) (hk : 0<k) (sz : vs.length≤m^k)
    (sub : S ⊆ G) (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2) (hl : ∀ v, load g D v ≤ W)
    (near : ∀ a ∈ D, AtMost phys G h (g a))
    (far : ∀ a ∈ D, ¬AtMost phys (avoid G S) (span h k) (g a))
    (live : 0<D.length) (size : S.length ≤ D.length * span h k) : Pay phys G S vs h k m W := by
  have d := separated_charge hv hm hk sz (G:=G) (H:=avoid G S)
    (fun _ e => (avoid_iff.mp e).1) hd hl near far
  have p : 0<S.length := by
    by_cases em : S=[]
    · have e : avoid G S = G := by rw [em];exact List.filter_eq_self.mpr (by simp)
      rw [e,Nat.sub_self,Nat.zero_mul] at d
      exact False.elim (Nat.not_le_of_lt (Nat.mul_pos live (Nat.pow_pos hm)) d)
    exact List.length_pos_iff.mpr em
  refine ⟨sub,progress p sub,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ size)
  rw [Nat.mul_right_comm D.length,tax,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ d

def Round (phys : E → V × V) (G : List E) (g : A → V × V) (D U R : List A)
    (b : A → List E) (H : Nat) := (U++R).Perm D ∧ Embeds g phys U G H H b ∧
      ∀ a ∈ R, ¬ AtMost phys (avoid G (U.flatMap b)) H (g a)

theorem failed {U R : List A} {b : A → List E}
    (hv : ∀ v, v ∈ vs) (hm : 0<m) (hk : 0<k) (sz : vs.length≤m^k)
    (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2) (hl : ∀ v, load g D v ≤ W)
    (near : ∀ a ∈ D, AtMost phys G h (g a))
    (r : Round phys G g D U R b (span h k)) (bad : U.length<R.length) :
    Pay phys G (U.flatMap b) vs h k m W := by
  have subR : R ⊆ D := fun _ a => r.1.mem_iff.mp (List.mem_append.mpr (.inr a))
  apply pay (D:=R) (g:=g) hv hm hk sz _ (fun a m => hd a (subR m)) _
    (fun a m => near a (subR m)) r.2.2 (by omega)
  · exact Nat.le_trans (length_budget (fun a m => (r.2.1.1 a m).2.1))
      (Nat.mul_le_mul_right _ (Nat.le_of_lt bad))
  · intro e w
    obtain ⟨a,m,d⟩ := List.mem_flatMap.mp w
    exact (r.2.1.1 a m).2.2 e d
  · intro v
    have l := hl v
    unfold load at l
    rw [←permMass r.1,appMass] at l
    exact Nat.le_trans (Nat.le_add_left _ _) l
end Repair52
