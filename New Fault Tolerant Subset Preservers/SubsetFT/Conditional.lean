import SubsetFT.Allocation
namespace SubsetFT.Attach
open Rect Transfer
variable {n a b g : Nat} {dir : Bool}


/-- Uniform finite forms. C absorbs the constant in Ω, and n₀
is the threshold from which hard rectangles are available. -/
def Hyp4 (dir : Bool) (C n₀ : Nat) :=
  ∀ n, n₀ ≤ n → 0 < n → ∀ a, 0 < a → a ≤ n →
    ∃ g m, ∃ F : Box n g, Shape dir F.G ∧ F.S.length ≤ a ∧
      F.T.length^2*(g+1) ≤ n*a ∧ n*a ≤ C*m ∧ F.forces dir m

def Hyp36 (C n₀ : Nat) :=
  ∀ n, n₀ ≤ n → 0 < n → ∀ a, 0 < a → a ≤ n →
    ∃ g m, ∃ F : Box n g, Shape false F.G ∧ F.S.length ≤ a ∧
      0 < g ∧ F.T.length^2*g ≤ n*a ∧ n*a ≤ C*m ∧ F.forces false m

def Conclusion (dir : Bool) (C n₀ : Nat) :=
  ∀ N, 41*(n₀+1) ≤ N → ∀ σ, 2 ≤ σ → σ ≤ N →
    ∃ m, N*σ ≤ 6724*C*m ∧ Result dir N σ m

theorem uniform {C n₀ : Nat} (hyp : ∀ n, n₀ ≤ n → 0 < n → ∀ a, 0 < a → a ≤ n →
    ∃ g m, ∃ F : Box n g, Shape dir F.G ∧ F.S.length ≤ a ∧
      F.T.length^2*(g+1) ≤ 2*(n*a) ∧ n*a ≤ C*m ∧ F.forces dir m) :
    Conclusion dir C n₀ := by
  intro N big σ lo hi
  let n := N/41
  let a := min n (σ/2)
  have pn : 0 < n := by unfold n;omega
  have an : a ≤ n := Nat.min_le_left _ _
  have pa : 0 < a := by unfold a;omega
  obtain ⟨g,m,F,shape,sa,cap,den,hard⟩ := hyp n (by unfold n;omega) pn a pa an
  refine ⟨m,?_,reduce F shape hard sa cap pn (by unfold n;omega) (by unfold a;omega) hi⟩
  have nn : N ≤ 82*n := by unfold n;omega
  have aa : σ ≤ 82*a := by unfold a;omega
  apply Nat.le_trans (Nat.mul_le_mul nn aa)
  rw [Nat.mul_assoc 6724 C]
  apply Nat.le_trans _ (Nat.mul_le_mul_left 6724 den)
  rw [show 6724 = 82*82 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem fromFour {C n₀ : Nat} (hyp : Hyp4 dir C n₀) : Conclusion dir C n₀ := by
  apply uniform
  intro n r h a p l
  obtain ⟨g,m,F,shape,sa,k,den,hard⟩ := hyp n r h a p l
  exact ⟨g,m,F,shape,sa,by omega,den,hard⟩

theorem theorem5 {C n₀ : Nat} (hyp : Hyp4 false C n₀) : Conclusion false C n₀ := fromFour hyp
theorem theorem6_lower {C n₀ : Nat} (hyp : Hyp4 true C n₀) : Conclusion true C n₀ := fromFour hyp

theorem theorem37 {C n₀ : Nat} (hyp : Hyp36 C n₀) : Conclusion false C n₀ := by
  apply uniform
  intro n r h a p l
  obtain ⟨g,m,F,shape,sa,hg,k,den,hard⟩ := hyp n r h a p l
  refine ⟨g,m,F,shape,sa,?_,den,hard⟩
  have := Nat.mul_le_mul_left (F.T.length^2) (show g+1 ≤ 2*g by omega)
  rw [Nat.mul_left_comm] at this
  omega

def Hyp8 (C D n₀ : Nat) :=
  ∀ n, n₀ ≤ n → 0 < n →
    ∃ g k m, ∃ F : Box n g, F.S.length ≤ k ∧ F.T.length ≤ k ∧ g ≤ k ∧
      k^3 ≤ C*n ∧ n^4 ≤ D*m^3 ∧ F.forces true m

def SingleConclusion (C D n₀ : Nat) :=
  ∀ N, (1+21*C)*(n₀+1) ≤ N →
    ∃ (G : Rel N) (s t : Fin N),
      ∀ H, Preserves G H (unit N) (onePair s t) (single true true) →
        ∀ E, Covers true H E → N^4 ≤ (2*(1+21*C))^4*D*E.length^3

theorem theorem39 {C D n₀ : Nat} (hyp : Hyp8 C D n₀) : SingleConclusion C D n₀ := by
  intro N big
  let M := 1+21*C
  let n := N/M
  have pm : 0 < M := by unfold M;omega
  have lb : n₀+1 ≤ n := (Nat.le_div_iff_mul_le pm).mpr (by rw [Nat.mul_comm];exact big)
  have pn : 0 < n := by omega
  obtain ⟨g,k,m,F,sk,tk,gk,sz,den,hard⟩ := hyp n (by omega) pn
  obtain ⟨I,force⟩ := F.square sk tk gk hard
  obtain ⟨u,l,r,G,s,t,h⟩ := I.theorem39 force
  have room : u ≤ N := by
    apply Nat.le_trans _ (Nat.mul_div_le N M)
    change u ≤ (1+21*C)*n
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  let E := Expansion.mkPad (Nat.lt_of_lt_of_le pn l) room
  refine ⟨E.net G,E.up s,E.up t,?_⟩
  intro H pr L cover
  have hardH := E.cover (h _ (Expansion.restore pr (by
    rintro i j ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩)))
  have le : m ≤ L.length := hardH L cover
  have rate : N ≤ 2*M*n := by
    have bound : N < (n+1)*M := (Nat.div_lt_iff_lt_mul pm).mp (Nat.lt_succ_self n)
    have := Nat.mul_le_mul_right M (show n+1 ≤ 2*n by omega)
    rw [Nat.mul_right_comm 2 M]
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left rate 4)
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans den (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)))

theorem theorem9 {C D n₀ : Nat} (hyp : Hyp8 C D n₀) :
    ∀ N, (1+21*C)*(n₀+1) ≤ N →
    ∃ (G : Rel N) (s t : Fin N),
      ∀ H, Preserves G H (unit N) (onePair s t) (General true) →
        ∀ E, Covers true H E → N^4 ≤ (2*(1+21*C))^4*D*E.length^3 := by
  intro N big
  obtain ⟨G,s,t,k⟩ := theorem39 hyp N big
  exact ⟨G,s,t,fun H h => k H ⟨h.1,fun _ z => h.2 _ (.inl z)⟩⟩
end SubsetFT.Attach
