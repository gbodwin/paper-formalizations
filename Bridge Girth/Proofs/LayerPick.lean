import ProductCount
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

namespace Cut
open Dye
variable {I : Type} {color : P → I} {L : I → Nat → W → Prop} {r : P}
    {m t h B : Nat} {deleted : W → V → Prop}

variable {ws pool : List W} {family : List (List W)} {d l : Nat}

/-- Conditional expectation for sampling L different vertices. At most
one eighth of the remaining choices lie in each fixed small set. -/
theorem one (pool : List W) (nonempty : 0<pool.length)
    (fit : ∀ S∈family, 8*count pool (· ∈ S) ≤ pool.length) (f : List W → Nat) :
    ∃ x∈pool, 8*total family (fun S => f S * flag (x∈S)) ≤ total family f := by
  let g := fun x => total family (fun S => f S * flag (x∈S))
  obtain ⟨x,i,_,_,best⟩ := ends pool g (List.length_pos_iff.mp nonempty)
  refine ⟨x,i,?_⟩
  have e : total pool g = total family (fun S => f S * count pool (· ∈ S)) := by
    unfold g
    rw [swap]
    apply Dye.eq
    intro S _
    rw [scale,flags]
  have a : pool.length * g x ≤ total pool g := by
    simpa only [Dye.const] using mon (fun y h => (best y h).1)
  have b : 8*total pool g ≤ pool.length * total family f := by
    rw [e,← scale,← scale]
    apply mon
    intro S h
    rw [Nat.mul_left_comm,Nat.mul_comm pool.length]
    exact Nat.mul_le_mul_left _ (fit S h)
  apply Nat.le_of_mul_le_mul_left _ nonempty
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left 8 a) b

theorem layer (nd : pool.Nodup) (space : d+2*l ≤ 2*pool.length)
    (fit : ∀ S∈family, 16*S.length≤d) (f : List W → Nat) :
    ∃ block rest : List W, block.Nodup ∧ block⊆pool ∧ block.length=l ∧
      rest.Nodup ∧ rest⊆pool ∧ rest.length+l=pool.length ∧
      (∀ x∈block, x∉rest) ∧
      8^l * total family (fun S => f S * flag (block⊆S)) ≤ total family f := by
  induction l generalizing pool f with
  | zero => exact ⟨[],pool,by simp,by simp,rfl,nd,List.Subset.refl _,rfl,by simp,by simp [flag]⟩
  | succ l ih =>
    have cap : ∀ S∈family, 8*count pool (· ∈ S) ≤ pool.length := by
      intro S i
      have b : count pool (· ∈ S) ≤ S.length :=
        (sub.nodup nd).length_le_of_subset (fun {_} j => (sel.mp j).2)
      have := fit S i
      omega
    obtain ⟨x,i,a⟩ := one pool (by omega) cap f
    have le := List.length_erase_of_mem i
    obtain ⟨u,r,v,m,k',j,z,w,c,h⟩ := ih (nd.erase x) (by omega) (fun S => f S * flag (x∈S))
    have ne : x∉pool.erase x := nd.not_mem_erase
    refine ⟨x::u,r,List.nodup_cons.mpr ⟨fun q => ne (m q),v⟩,
      List.cons_subset.mpr ⟨i,List.Subset.trans m List.erase_subset⟩,by simp [k'],j,
      List.Subset.trans z List.erase_subset,by omega,?_,?_⟩
    · intro y yi
      rcases List.mem_cons.mp yi with rfl|t
      · exact fun q => ne (z q)
      exact c y t
    have eq : ∀ S, f S * flag (x::u⊆S) = f S * flag (x∈S) * flag (u⊆S) := by
      intro S
      by_cases a : x∈S <;> by_cases b : u⊆S <;> simp [flag,List.cons_subset,a,b]
    simp only [eq]
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 h) a

def Layers (pool : List W) (t l : Nat) (J : Nat → List W) :=
  (∀ i, i<t → (J i).Nodup ∧ J i ⊆ pool ∧ (J i).length=l) ∧
    ∀ i j, i<j → j<t → ∀ x∈J i, x∉J j

def Fail (J : Nat → List W) (t : Nat) (S : List W) := ∃ i, i<t ∧ J i⊆S

theorem group (nd : pool.Nodup) (space : d+2*(t*l) ≤ 2*pool.length)
    (fit : ∀ S∈family, 16*S.length≤d) (f : List W → Nat) :
    ∃ J, Layers pool t l J ∧
      8^l * total family (fun S => f S * flag (Fail J t S)) ≤ t * total family f := by
  induction t generalizing pool with
  | zero => exact ⟨fun _ => [],by simp [Layers],by simp [Fail,flag,Dye.const]⟩
  | succ t ih =>
    rw [Nat.succ_mul t l] at space
    obtain ⟨u,r,v,m,k',j,z,w,c,h⟩ := layer (l:=l) nd (by omega) fit f
    obtain ⟨J,⟨a,b⟩,e⟩ := ih j (by omega)
    let K := fun i => match i with | 0 => u | n+1 => J n
    refine ⟨K,⟨?_,?_⟩,?_⟩
    · intro i lt
      cases i with
      | zero => exact ⟨v,m,k'⟩
      | succ i =>
        obtain ⟨nd',s',l'⟩ := a i (by omega)
        exact ⟨nd',List.Subset.trans s' z,l'⟩
    · intro i j ij jt x xi xj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact c x xi ((a j (by omega)).2.1 xj)
        | succ i => exact b i j (by omega) (by omega) x xi xj
    have bound : ∀ S∈family, f S * flag (Fail K (t+1) S) ≤
        f S * flag (Fail J t S) + f S * flag (u⊆S) := by
      intro S _
      by_cases p : Fail K (t+1) S
      · have y : Fail J t S ∨ u⊆S := by
          obtain ⟨i,o,inc⟩ := p
          cases i with
          | zero => exact .inr inc
          | succ i => exact .inl ⟨i,by omega,inc⟩
        rcases y with y|y <;> simp [flag,p,y]
      simp [flag,p]
    have g := Nat.mul_le_mul_left (8^l) (mon bound)
    rw [add,Nat.mul_add] at g
    rw [Nat.succ_mul]
    exact Nat.le_trans g (Nat.add_le_add e h)
end Cut
end Bridge.Clean.Offline
