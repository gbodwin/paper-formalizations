import Minimum56
set_option autoImplicit false
open Hierarchy Hierarchy.High Hierarchy.Upper Terminal Finset
open scoped Classical
noncomputable section
namespace Ring56
variable {γ n m : ℕ} {V X Y : Type} {G : Graph V} {H : Graph X} {U : Finset V}
open scoped Fin.NatCast


abbrev R (γ : ℕ) := Fin (2*γ+2)
abbrev loop (γ : ℕ) := input (SimpleGraph.cycleGraph (2*γ+2))

theorem next (x : R γ) : (loop γ).adj x (x+1) :=
  SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left _ _))

theorem full {W : Finset (R γ)} (h : Thick (loop γ) W) (m : W.Nonempty) : W=univ := by
  obtain ⟨x,p⟩ := m
  have up (y) (e : y ∈ W) : y+1 ∈ W := by
    obtain ⟨z,v,w,u⟩ := h _ e (y-1)
    rcases SimpleGraph.cycleGraph_adj.mp w with s|s
    · exact False.elim (u (eq_sub_iff_add_eq.mpr (by rw [← s];abel)))
    rwa [← sub_eq_iff_eq_add'.mp s]
  have all (i : ℕ) : x+(i : R γ) ∈ W := by
    induction i with
    | zero => simpa using p
    | succ j ih => simpa [add_assoc] using up _ ih
  apply eq_univ_of_forall
  intro y
  have e : ((y-x).val : R γ) = y-x := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (y-x).isLt]
  simpa [e] using all (y-x).val

theorem tall : Tall (loop γ) γ := by
  apply tall_of_lower
  intro W h m
  rw [full h m,card_univ,Fintype.card_fin]

theorem arc (x : R γ) (d : ℕ) (e : d<2*γ+2) :
    ∃ y, ∃ p : (loop γ).simple.Walk x y, y=x+(d : R γ) ∧ p.IsPath ∧ p.length=d ∧
      (∀ z ∈ p.support, ∃ i : ℕ, i≤d ∧ z=x+(i : R γ)) ∧
      ∀ i : ℕ, i<d → s(x+(i : R γ),x+(i : R γ)+1) ∈ p.edges := by
  induction d generalizing x with
  | zero =>
    refine ⟨x,.nil,by simp,by simp,rfl,?_,by simp⟩
    intro z h
    exact ⟨0,le_rfl,by simpa using h⟩
  | succ d ih =>
    obtain ⟨y,p,rfl,w,g,t,u⟩ := ih (x+1) (by omega)
    have a : x ∉ p.support := by
      intro m
      obtain ⟨i,l,k⟩ := t x m
      have c : ((i+1:ℕ):R γ)=0 := by
        apply add_left_cancel (a:=x)
        rw [add_zero]
        simpa [add_assoc,add_comm (1:R γ)] using k.symm
      have z := congrArg Fin.val c
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_zero] at z
      omega
    have ad : (loop γ).simple.Adj x (x+1) := next x
    refine ⟨_,.cons ad p,by push_cast;abel,w.cons a,by simp [g],?_,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|v
      · exact ⟨0,by omega,by simp⟩
      obtain ⟨i,l,rfl⟩ := t z v
      exact ⟨i+1,by omega,by push_cast;abel⟩
    intro i v
    cases i with
    | zero => simp
    | succ i =>
      have b : x+((i+1:ℕ):R γ)=x+1+(i : R γ) := by push_cast;abel
      rw [b]
      exact List.mem_cons_of_mem _ (u i (by omega))
end Ring56
end
