import Base57
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.High Finset
open scoped Classical
noncomputable section
namespace Terminal
variable {V : Type} {G H : Graph V} {x y u v : V} {γ a b t : ℕ}

variable [Fintype V] {X Y : Finset V} {C D c : ℕ}

/-- Finite lower-base construction with the selected graph and masks.
Choose a = γ-i and b = i-1, where 1 ≤ i ≤ γ. -/
theorem actual (g : Tall G γ) (hn : 0<Fintype.card V)
    (deg : ∀ z, t+γ+1 ≤ (nbr G univ z).card)
    (depth : a+b+1=γ) (slot : Disjoint X Y)
    (hx : Fintype.card V ≤ C*(X.card*t^a)) (hy : Fintype.card V ≤ D*(Y.card*t^b))
    (hc : 0<c)
    (budget : 2*((C+1)*(D+1))*(X.card*Y.card*γ) ≤ c*(Fintype.card V*t)) :
    ∃ (S T : Finset V) (A : Finset (↥S × ↥T))
      (B : Basis V (fun x : ↥S => x.val) (fun y : ↥T => y.val) A γ 1),
      S.card=X.card ∧ T.card=Y.card ∧ Disjoint S T ∧
      Tall (keep G S T γ) γ ∧ B.mask (fun _ => True) = (keep G S T γ).adj ∧
      Fintype.card V*t ≤ 2*((C+1)*(D+1))*(keep G S T γ).simple.edgeFinset.card ∧
      (keep G S T γ).simple.edgeFinset.card ≤ 2*(A.card*γ*(2*c)*γ) ∧
      ∀ e ∈ (keep G S T γ).simple.edgeFinset, ∃ z ∈ pairs G S T γ,
        e ∈ route G S T γ z ∧ ∀ w : G.simple.Walk z.1.val z.2.val,
          w.length ≤ γ+1 → γ ≤ w.length ∧ e ∈ w.edges := by
  obtain ⟨S,T,s,r,d,h⟩ := sample g hn deg depth slot hx hy
  have g' : Tall (keep G S T γ) γ := le_trans g (SimpleGraph.egirth_anti (keep_le G S T γ))
  have b : Fintype.card V*t ≤ 2*((C+1)*(D+1))*(kept G S T γ).card := by
    rw [mul_assoc 2]
    exact (density G (fun z => le_trans (by omega) (deg z))).trans (Nat.mul_le_mul_left 2 h)
  have u : S.card*T.card*γ ≤ c*(kept G S T γ).card := by
    rw [s,r]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2*((C+1)*(D+1)))
    rw [mul_left_comm _ c]
    exact budget.trans (Nat.mul_le_mul_left _ b)
  obtain ⟨A,m,n,p⟩ := select G S T γ g hc u
  obtain ⟨B,z⟩ := basis G S T γ g A m p
  refine ⟨S,T,A,B,s,r,d,g',z,?_⟩
  rw [kept_eq]
  refine ⟨b,n,?_⟩
  intro e h
  obtain ⟨q,j,w⟩ := covered G S T γ g e h
  obtain ⟨p,hp,k,i,_⟩ := along G S T γ q j
  refine ⟨q,j,w,fun u a => ?_⟩
  rw [i,List.mem_toFinset] at w
  have f := g.required hp k u a
  exact ⟨f.1,f.2 w⟩
end Terminal
end
