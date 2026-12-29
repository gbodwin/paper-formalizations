prelude
import Same54
namespace Pack55
open JointCover Fabric Moving Coordinate
variable {A V : Type} [DecidableEq V] [DecidableEq A] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}

def pack (g : A → V × V) (G : List (V × V)) (T H : Nat) :
    List A → List A × (A → List (V × V))
  | [] => ([],fun _ => [])
  | a::D =>
    let (X,p) := pack g G T H D
    match Waves.path id (usable G (D.flatMap p) T) H (g a) with
    | some u => (X,fun x => if x=a then u else p x)
    | none => (a::X,fun x => if x=a then [] else p x)

theorem checked (g : A → V × V) (G : List (V × V)) (nd : D.Nodup) (T H : Nat) :
    ∃ X p, pack g G T H D = (X,p) ∧ X.Sublist D ∧
      (∀ a ∈ D, a ∉ X → Connects id G H (g a) (p a)) ∧
      (∀ e, mass (D.flatMap p) (hit e) ≤ T+H) ∧
      (D.flatMap p).length + X.length*H ≤ D.length*H ∧
      (∀ a ∈ X, ¬AtMost id (usable G (D.flatMap p) T) H (g a)) := by
  induction D with
  | nil => exact ⟨[],fun _ => [],rfl,.slnil,by simp,by simp,by simp,by simp⟩
  | cons a D ih =>
    obtain ⟨m,d⟩ := List.nodup_cons.mp nd
    obtain ⟨X,p,eq,sub,conn,cost,len,bad⟩ := ih d
    simp only [pack,eq]
    cases found : Waves.path id (usable G (D.flatMap p) T) H (g a) with
    | some u =>
      obtain ⟨t,l,sup⟩ := Waves.sound found
      refine ⟨X,fun x => if x=a then u else p x,rfl,.cons a sub,?_,?_,?_,?_⟩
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
    | none =>
      have good := Waves.complete found
      refine ⟨a::X,fun x => if x=a then [] else p x,rfl,.cons_cons a sub,?_,?_,?_,?_⟩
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
end Pack55

