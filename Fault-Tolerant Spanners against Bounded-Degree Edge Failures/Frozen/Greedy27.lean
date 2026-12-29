prelude
import Barrier27
namespace Coordinate
open JointCover Fabric Moving
variable {A V : Type} [DecidableEq V] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}

theorem subsetCost {X : List A} (nd : D.Nodup) (w : A → Nat)
    (support : ∀ x ∈ D, x ∉ X → w x=0) : mass D w ≤ mass X w := by
  classical
  have le : mass D w ≤ mass D (fun x => mass X (fun y => w y * hit y x)) := by
    apply mono
    intro x h
    by_cases m : x ∈ X
    · simpa [hit] using summand m (fun y => w y * hit y x)
    · rw [support x h m];omega
  apply Nat.le_trans le
  rw [swapMass]
  apply mono
  intro y _
  have c := Nat.mul_le_mul_left (w y) (oneHit nd y)
  rw [Nat.mul_one,Nat.mul_comm,←mscale] at c
  simpa only [Nat.mul_comm] using c

variable [DecidableEq A]
omit [DecidableEq V] in
theorem update {a : A} (m : a ∉ D) (p : A → List (V × V)) (u : List (V × V)) :
    (a::D).flatMap (fun x => if x=a then u else p x) = u++D.flatMap p := by
  rw [List.flatMap_cons,ite_eq_left rfl]
  congr 1
  unfold List.flatMap
  rw [show D.map (fun x => if x=a then u else p x) = D.map p by
    apply List.map_congr_left
    intro x hx
    simp [show x≠a by intro e;exact m (e ▸ hx)]]

omit [DecidableEq A] in
theorem pass (g : A → V × V) (G : List (V × V)) (nd : D.Nodup) (T H : Nat) :
    ∃ X : List A, X.Sublist D ∧ ∃ p : A → List (V × V),
      (∀ a ∈ D, a ∉ X → Connects id G H (g a) (p a)) ∧
      (∀ e, mass (D.flatMap p) (hit e) ≤ T+H) ∧
      (D.flatMap p).length + X.length*H ≤ D.length*H ∧
      (∀ a ∈ X, ¬AtMost id (usable G (D.flatMap p) T) H (g a)) := by
  classical
  induction D with
  | nil => exact ⟨[],.slnil,fun _ => [],by simp,by simp,by simp,by simp⟩
  | cons a D ih =>
    obtain ⟨m,d⟩ := List.nodup_cons.mp nd
    obtain ⟨X,sub,p,conn,cost,len,bad⟩ := ih d
    by_cases good : AtMost id (usable G (D.flatMap p) T) H (g a)
    · obtain ⟨u,t,l,sup⟩ := good
      refine ⟨X,.cons a sub,fun x => if x=a then u else p x,?_,?_,?_,?_⟩
      · intro x hx no
        dsimp only
        rcases List.mem_cons.mp hx with rfl | h
        · rw [ite_eq_left rfl]
          exact ⟨t,l,fun e he => (List.mem_filter.mp (sup e he)).1⟩
        · rw [ite_eq_right (show x≠a by intro e;exact m (e ▸ h))]
          exact conn x h no
      · intro e
        rw [update m,appMass]
        by_cases he : e ∈ u
        · have b := of_decide_eq_true (List.mem_filter.mp (sup e he)).2
          have v : mass u (hit e) ≤ mass u (fun _ => 1) :=
            mono (fun x _ => by unfold hit;split <;> decide)
          rw [mconst,Nat.mul_one] at v
          omega
        · have z : mass u (hit e) ≤ mass u (fun _ => 0) :=
            mono (fun x hx => by simp [hit,show x≠e by intro eq;exact he (eq ▸ hx)])
          rw [mconst,Nat.mul_zero] at z
          have := cost e
          omega
      · rw [update m,List.length_append,List.length_cons,Nat.succ_mul];omega
      · rw [update m]
        intro x hx ok
        obtain ⟨q,t,l,y⟩ := ok
        apply bad x hx
        refine ⟨q,t,l,?_⟩
        intro e he
        obtain ⟨r,k⟩ := List.mem_filter.mp (y e he)
        rw [appMass] at k
        exact List.mem_filter.mpr ⟨r,decide_eq_true (Nat.lt_of_le_of_lt
          (Nat.le_add_left _ _) (of_decide_eq_true k))⟩
    · refine ⟨a::X,.cons_cons a sub,fun x => if x=a then [] else p x,?_,?_,?_,?_⟩
      · intro x hx no
        dsimp only
        have n : x≠a ∧ x ∉ X := by simpa using no
        rw [ite_eq_right n.1]
        exact conn x ((List.mem_cons.mp hx).resolve_left n.1) n.2
      · rw [update m,List.nil_append];exact cost
      · rw [update m,List.nil_append,List.length_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
        omega
      · rw [update m,List.nil_append]
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact good
        · exact bad x h
end Coordinate
