import Loop56
set_option autoImplicit false
open Hierarchy Hierarchy.High Hierarchy.Upper Terminal Finset
open scoped Classical
noncomputable section
namespace Ring56
variable {γ n m : ℕ} {V X Y : Type} {G : Graph V} {H : Graph X} {U : Finset V}

open scoped Fin.NatCast

def side (x : R γ) : Prop := if γ=1 then x.val%2=0 else x.val≤γ
def A (γ : ℕ) := univ.filter (side (γ:=γ))
def B (γ : ℕ) := univ.filter (fun x : R γ => ¬side x)

theorem opposite (x : R γ) (hg : 0<γ) (m : γ=1 ∨ x.val≠0 ∧ x.val≠γ+1) :
    side x ↔ ¬side (x+(γ:R γ)) := by
  unfold side
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : γ<2*γ+2)]
  have := x.isLt
  by_cases h : x.val+γ < 2*γ+2
  · rw [Nat.mod_eq_of_lt h]
    split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : 2*γ+2 ≤ x.val+γ),Nat.mod_eq_of_lt (by omega : x.val+γ-(2*γ+2)<2*γ+2)]
  split <;> omega

theorem meet (x : R γ) (hg : 0<γ) :
    ∃ y z, ∃ p : (loop γ).simple.Walk y z, (side y ↔ ¬ side z) ∧
      p.IsPath ∧ p.length=γ ∧ s(x,x+1) ∈ p.edges := by
  by_cases q : γ=1 ∨ x.val≠0 ∧ x.val≠γ+1
  · obtain ⟨z,p,rfl,h,e,_,u⟩ := arc x γ (by omega)
    exact ⟨_,_,p,opposite x hg q,h,e,by simpa using u 0 hg⟩
  have q' : (x-1).val≠0 ∧ (x-1).val≠γ+1 := by
    rw [Fin.val_sub,Fin.val_one]
    by_cases j : x.val=0
    · rw [j,add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.mod_eq_sub_mod (by omega : 2*γ+2 ≤ 2*γ+2-1+x.val),Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨z,p,rfl,h,e,_,u⟩ := arc (x-1) γ (by omega)
  exact ⟨_,_,p,opposite _ hg (.inr q'),h,e,by simpa using u 1 (by omega)⟩

def Serves (G : Graph V) (S T : Finset V) (γ : ℕ) : Prop :=
  ∀ x y, G.adj x y → ∃ u ∈ S, ∃ v ∈ T, ∃ p : G.simple.Walk u v,
    p.IsPath ∧ p.length=γ ∧ s(x,y) ∈ p.edges

theorem circleServes (hg : 0<γ) : Serves (loop γ) (A γ) (B γ) γ := by
  intro x y e
  obtain ⟨w,r⟩ : ∃ w : R γ, s(x,y)=s(w,w+1) := by
    rcases SimpleGraph.cycleGraph_adj.mp e with h|h
    · exact ⟨y,by rw [sub_eq_iff_eq_add'.mp h,Sym2.eq_swap]⟩
    exact ⟨x,by rw [sub_eq_iff_eq_add'.mp h]⟩
  obtain ⟨u,v,p,f,d,l,a⟩ := meet w hg
  rw [r]
  by_cases j : side u
  · exact ⟨u,mem_filter.mpr ⟨mem_univ _,j⟩,v,mem_filter.mpr ⟨mem_univ _,f.mp j⟩,p,d,l,a⟩
  have j' := not_not.mp (mt f.mpr j)
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,j'⟩,u,mem_filter.mpr ⟨mem_univ _,j⟩,p.reverse,
    d.reverse,by simpa using l,by simpa using a⟩

theorem circle (n : ℕ) (hn : 3≤n) :
    ∃ x, ∃ p : (SimpleGraph.cycleGraph n).Walk x x, p.IsCycle ∧ p.length=n := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  exact ⟨_,_,SimpleGraph.cycleGraph.isCycle_cycle (n:=m),SimpleGraph.cycleGraph.length_cycle⟩

end Ring56
end
