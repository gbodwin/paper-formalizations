import Join56
set_option autoImplicit false
open Hierarchy Hierarchy.High Hierarchy.Upper Terminal Finset
open scoped Classical
noncomputable section
namespace Ring56
variable {γ n m : ℕ} {V X Y : Type} {G : Graph V} {H : Graph X} {U : Finset V}

open scoped Fin.NatCast

open Tower Filter
variable {a b i C t : ℕ}

theorem scale (hg : 0<γ) (hc : 0<C) (hn : (2*C*(γ+1))^γ ≤ n) :
    ∃ t : ℕ, γ+1 ≤ t ∧ (2*C*t)^γ ≤ n ∧ n ≤ (4*C*t)^γ := by
  have ex : ∃ t : ℕ, n < (2*C*(t+1))^γ := ⟨n,lt_of_lt_of_le
    (lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left _ (by omega)))
    (Nat.le_self_pow hg.ne' _)⟩
  let t := Nat.find ex
  have u : n < (2*C*(t+1))^γ := Nat.find_spec ex
  have h : γ+1 ≤ t := by
    by_contra! l
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ l) _).trans hn)) u
  refine ⟨t,h,?_,?_⟩
  · have w := Nat.find_min ex (show t-1<t by omega)
    rwa [Nat.sub_add_cancel (by omega : 1≤t),not_lt] at w
  apply u.le.trans
  apply Nat.pow_le_pow_left
  rw [show 4*C*t=2*C*(2*t) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

def Essential (G : Graph V) (S T : Finset V) (γ : ℕ) : Prop :=
  ∀ x y, G.adj x y → ∃ u ∈ S, ∃ v ∈ T, (∃ p : G.simple.Walk u v, p.IsPath ∧ p.length=γ) ∧
    ∀ w : G.simple.Walk u v, w.length≤γ+1 → γ≤w.length ∧ s(x,y) ∈ w.edges

theorem demands (g : Tall G γ) {S T : Finset V} (h : Serves G S T γ) : Essential G S T γ := by
  intro x y e
  obtain ⟨u,c,v,d,p,i,l,f⟩ := h x y e
  refine ⟨u,c,v,d,⟨p,i,l⟩,?_⟩
  intro w k
  obtain ⟨a,b⟩ := g.required i l w k
  exact ⟨a,b f⟩

def Charge (γ C : ℕ) := 2*((reserve γ C+1)*(reserve γ C+1))

def Result (N γ i C : ℕ) : Prop :=
  ∃ t : ℕ, t^γ≤N ∧ N≤2*reserve γ C*t^γ ∧
    ∃ (V : Type) (inst : Fintype V), letI := inst; ∃ (H : Graph V) (S T : Finset V),
    Fintype.card V=N ∧ H.simple.egirth=↑(2*γ+2:ℕ) ∧
    N*t≤2*Charge γ C*H.simple.edgeFinset.card ∧ Disjoint S T ∧
    t^i≤S.card ∧ S.card≤t^i+(2*γ+2) ∧
    t^(γ+1-i)≤T.card ∧ T.card≤t^(γ+1-i)+(2*γ+2) ∧ Essential H S T γ
theorem assemble (hg : 0<γ) (hc : 0<C) (ht : γ+1≤t)
    (lo : (2*C*t)^γ ≤ n) (hi : n ≤ (4*C*t)^γ)
    (hn : 2*γ+2≤n) (depth : a+b+1=γ) (G : SimpleGraph (Fin n))
    (g : ↑(2*γ+2:ℕ) ≤ G.egirth) (deg : ∀ z, n≤(C*G.degree z)^γ)  :
    Result (n+(2*γ+2)) γ (b+1) C := by
  have pos : 0<t := by omega
  obtain ⟨u,v,w,j⟩ := requirements hg hc ht lo hi depth
  obtain ⟨S,T,s,r,d⟩ := slots u
  have p : t^γ≤n := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _).trans lo
  have e : Tall (input G) γ := g
  obtain ⟨X,Y,_,_,x,y,z,h,_,c,_⟩ := actual e (by rw [Fintype.card_fin];exact lt_of_lt_of_le (by positivity) p)
    (ready hg hc ht lo deg) depth d
    (C:=reserve γ C) (D:=reserve γ C) (c:=fee γ C)
    (by rwa [s,Fintype.card_fin]) (by rwa [r,Fintype.card_fin])
    (by unfold fee;positivity) (by rwa [Fintype.card_fin,s,r])
  let K := keep (input G) X Y γ
  have cx : (A γ).card≤2*γ+2 := by simpa [R] using card_le_univ (A γ)
  have cy : (B γ).card≤2*γ+2 := by simpa [R] using card_le_univ (B γ)
  rw [Fintype.card_fin] at c
  rw [s] at x
  rw [r] at y
  rw [mul_pow] at hi
  refine ⟨t,by omega,by rw [mul_assoc];unfold Tower.reserve;omega,Fin n ⊕ R γ,inferInstance,
    join K (loop γ),X.disjSum (A γ),Y.disjSum (B γ),by simp [R],exactJoin h hg,?_,?_,?_⟩
  · have l : n*t ≤ Charge γ C*(join K (loop γ)).simple.edgeFinset.card :=
      c.trans (Nat.mul_le_mul_left _ (countJoin K _))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_right _ (show n+(2*γ+2)≤2*n by omega)).trans
      (by rw [mul_assoc];exact Nat.mul_le_mul_left _ l)
  · apply disjoint_left.mpr
    intro u l k
    cases u with
    | inl u => exact disjoint_left.mp z (by simpa using l : u ∈ X) (by simpa using k)
    | inr u =>
      simp [A,B] at l k
      exact k l
  rw [card_disjSum,card_disjSum,x,y,show γ+1-(b+1)=a+1 by omega]
  exact ⟨by omega,by omega,by omega,by omega,
    demands (joint h tall) (combine (keptServes _ _ _ _) (circleServes hg))⟩

theorem full56 (hg : 0<γ) (gc : Conjecture γ) (ha : 1 ≤ i) (hb : i≤γ) :
    ∃ C, 0<C ∧ ∀ᶠ N : ℕ in atTop, Result N γ i C := by
  obtain ⟨C,hc,w⟩ := gc
  obtain ⟨L,hL⟩ := eventually_atTop.1 w
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop (L+(2*C*(γ+1))^γ+2*(2*γ+2))] with N hN
  let n := N-(2*γ+2)
  obtain ⟨G,g,deg⟩ := hL n (by unfold n;omega)
  obtain ⟨t,ht,lo,hi⟩ := scale hg hc (show (2*C*(γ+1))^γ ≤ n by unfold n;omega)
  have j := assemble hg hc ht lo hi (by unfold n;omega)
    (a:=γ-i) (b:=i-1) (by omega) G g deg
  rwa [show n+(2*γ+2)=N by unfold n;omega,Nat.sub_add_cancel ha] at j

end Ring56
end
