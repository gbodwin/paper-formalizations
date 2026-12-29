prelude
import Wave52
namespace Repair52
open JointCover Host Fabric
variable {V E A : Type} [DecidableEq E] [DecidableEq V] [DecidableEq A]
  {phys : E → V × V} {g : A → V × V} {G S input K : List E} {vs : List V}
  {h k m W : Nat} {D : List A}

def run (phys : E → V × V) (G : List E) (g : A → V × V) (D : List A)
    (h k t : Nat) := perform (sweep G g (fun G => Waves.path phys G (span h k))) t D

theorem solve (hv : ∀ v, v ∈ vs) (hm : 0<m) (hk : 0<k) (sz : vs.length≤m^k)
    (nd : D.Nodup) (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2) (hl : ∀ v, load g D v ≤ W)
    (near : ∀ a ∈ D, AtMost phys G h (g a)) (t : Nat) (ht : vs.length*W<2^t) :
    branch (run phys G g D h k t) (fun S => Pay phys G S vs h k m W)
      (Embeds g phys D G (span h k) (t*span h k)) := by
  apply route _ _ hv hm hk sz nd hd hl near t (Nat.lt_of_le_of_lt (supply_bound hv hl) ht)
  apply correct
  intro X z
  split
  · exact Waves.complete (by assumption)
  · exact Waves.sound (by assumption)

def Book (phys : E → V × V) (input G K : List E) (vs : List V) (h k m W : Nat) :=
  Split input K G ∧ K.length*m^k + potential phys G vs h m k*tax h k m W ≤
    potential phys input vs h m k * tax h k m W

omit [DecidableEq V] [DecidableEq E] in
theorem start (phys : E → V × V) (input : List E) (vs : List V) (h k m W : Nat) :
    Book phys input input [] vs h k m W := ⟨fun _ => Iff.rfl,by simp⟩

omit [DecidableEq V] in
theorem advance (a : Book phys input G K vs h k m W) (b : Pay phys G S vs h k m W)
    (hm : 0<m) :
    Book phys input (avoid G S) (K++S) vs h k m W := by
  refine ⟨split_more a.1 b.1,?_⟩
  have x := b.2.2
  rw [Nat.sub_mul] at x
  have y := a.2
  have live : 0<S.length := by
    have l := b.2.1
    by_cases e : S=[]
    · rw [show avoid G S=G by rw [e];exact List.filter_eq_self.mpr (by simp)] at l;omega
    exact List.length_pos_iff.mpr e
  have := Nat.mul_pos live (Nat.pow_pos hm (n:=k))
  rw [List.length_append,Nat.add_mul]
  omega

omit [DecidableEq V] [DecidableEq E] in
theorem paid (a : Book phys input G K vs h k m W) (hm : 0<m) :
    K.length ≤ allowance vs.length h k m W := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm (n:=k))
  apply Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) a.2)
  apply Nat.le_trans (Nat.mul_le_mul_right _ bounded)
  unfold allowance
  exact Nat.le_of_eq (by ac_rfl)
end Repair52
