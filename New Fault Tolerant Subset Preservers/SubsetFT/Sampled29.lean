import SubsetFT.SampleBank
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat}

namespace Plan
theorem sampleSixth {K B k h : Nat} (sq : K*K ≤ 4*k) (upper : K*B^3 ≤ 40*n) {m : Nat}
    (le : m ≤ 89*(h*n*K*K*B)) :
    m^6 ≤ (1392*h)^6*n^8*k^5 := by
  have eq : (89*(h*n*K*K*B))^6 =
      (89*h)^6*n^6*(K*K)^5*(K*B^3)^2 := by
    simp only [Nat.mul_pow,← Nat.pow_mul,Nat.reduceMul]
    rw [show K^6 = K^5*K by rw [Nat.pow_succ],Nat.pow_two]
    ac_rfl
  apply Nat.le_trans (Nat.pow_le_pow_left le 6)
  rw [eq]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sq 5))
    (Nat.pow_le_pow_left upper 2))
  rw [Nat.mul_pow 89,Nat.mul_pow 4,Nat.mul_pow 40,Nat.mul_pow 1392,
    show n^8 = n^6*n^2 by rw [← Nat.pow_add]]
  have c : 89^6*4^5*40^2 ≤ (1392:Nat)^6 := by decide
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_right (h^6*(n^6*n^2)*k^5) c) ?_)
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

theorem sampleRestricted (F : Plan n Nat) (hu : F.w = unit n) (y : Fin n)
    (X S : Hit.V n) (nx : X.Nodup) (nd : S.Nodup)
    (below : ∀ x, x ∈ X → F.anc y x)
    (inj : ∀ i, i ∈ X → ∀ j, j ∈ X → F.d i = F.d j → i = j)
    (small : S.length ≤ (F.area y).length) (hk : 0 < S.length) :
    let N := (F.area y).length
    ∃ Z : Edges n, Z.length^6 ≤ 1392^6*N^8*S.length^5 ∧
      ∀ x, x ∈ X → ∀ t, t ∈ S → F.goal x t Z := by
  intro N
  obtain ⟨K,B,pk,pb,lim,sq,lo,hi⟩ := Multi.parameters small hk
  let L := K*B*B
  obtain ⟨D,l,k⟩ := Draw.bank F hu y S (Nat.mul_pos (Nat.mul_pos pk pb) pb) lo
  let W := F.area y
  have qx : X.length ≤ W.length :=
    nx.length_le_of_subset (fun i h => member_branch.mpr (below i h))
  obtain ⟨U,len,ok⟩ := regional F W X S (F.hood y (L+1)) (F.hood y (2*(L+1)))
    (fun x => (F.hood y (3*(L+1)) x).length) (fun x t Z => F.goal x t (Z ++ D))
    (by
      intro i j A B sub h
      apply growGoal _ h
      intro e he
      exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ (sub a))
        (fun a => List.mem_append_right _ a)) nd pk pb lim qx (F.hood_cost y X K B nx inj)
    (by
      intro x _ z hz
      obtain ⟨yz,nearZ⟩ := mem_hood.mp hz
      refine ⟨member_branch.mpr yz,?_,?_⟩
      · intro v hv
        obtain ⟨yv,nv⟩ := mem_hood.mp hv
        exact mem_hood.mpr ⟨yv,by unfold near at *;omega⟩
      · have h : (F.hood y (2*(L+1)) z).Nodup := branch_nd.sublist List.filter_sublist
        apply h.length_le_of_subset
        intro v hv
        obtain ⟨yv,nv⟩ := mem_hood.mp hv
        exact mem_hood.mpr ⟨yv,by unfold near at *;omega⟩)
    (fun x hx t ht => F.localJob hu y x t (below x hx) D (by
      rintro xt Z ⟨i,j,a,b,c,left,m,right,best,long⟩
      exact k t ht x (below x hx) xt Z ⟨i,j,a,b,c,left,m,right,best,by omega⟩))
  refine ⟨U ++ D,?_,ok⟩
  have ndB : N ≤ N*B := by simpa using Nat.mul_le_mul_left N (show 1 ≤ B from pb)
  have seed : D.length ≤ 5*(N*K*K*B) := by
    apply Nat.le_trans l
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt lim)
      (show 4*N*B + N ≤ 5*(N*B) by rw [Nat.mul_assoc];omega))
    exact Nat.le_of_eq (by ac_rfl)
  rw [List.length_append]
  have b : U.length + D.length ≤ 89*(1*N*K*K*B) := by
    change U.length ≤ 84*(N*K*K*B) at len
    rw [Nat.one_mul]
    omega
  simpa using sampleSixth sq hi b

/-- Proposition 29 without a logarithm. The chain condition only
requires that all faults are on the root path to z and below y. -/
theorem sampled29 (F : Plan n Nat) (hu : F.w = unit n) (y z : Fin n)
    (X S : Hit.V n) (nx : X.Nodup) (nd : S.Nodup)
    (chain : ∀ x, x ∈ X → F.anc y x ∧ F.anc x z) :
    let N := (F.area y).length
    ∃ Z : Edges n, Z.length^6 ≤ 1392^6*N^8*S.length^5 ∧
      Preserves F.G (keep F.G (Z ++ F.H)) F.w (rootPairs F.s S) (restricted X) := by
  intro N
  let V := S.filter fun t => (F.area y).contains t
  have mem : ∀ t, t ∈ V ↔ t ∈ S ∧ F.anc y t := by
    intro t
    simp [V,area,anc,member_branch]
  have nV : V.Nodup := nd.sublist List.filter_sublist
  have small : V.length ≤ N := nV.length_le_of_subset (fun t h => member_branch.mpr ((mem t).mp h).2)
  have inj : ∀ i, i ∈ X → ∀ j, j ∈ X → F.d i = F.d j → i = j := by
    intro i hi j hj eq
    have a := (chain i hi).2
    have b := (chain j hj).2
    unfold anc at a b
    rw [hu] at a b
    exact inject a b eq
  obtain ⟨Z,l,k⟩ : ∃ Z : Edges n, Z.length^6 ≤ 1392^6*N^8*V.length^5 ∧
      ∀ x, x ∈ X → ∀ t, t ∈ V → F.goal x t Z := by
    by_cases h : V = []
    · rw [h];exact ⟨[],by simp,by simp⟩
    exact sampleRestricted F hu y X V nx nV (fun x hx => (chain x hx).1) inj small
      (List.length_pos_iff.mpr h)
  refine ⟨Z,Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (List.length_filter_le _ _) _)),F.finish ?_⟩
  intro x hx t ht
  by_cases xt : F.anc x t
  · exact k x hx t ((mem t).mpr ⟨ht,((chain x hx).1).trans xt⟩)
  rintro _ ⟨_,q,le⟩
  obtain ⟨_,r,j⟩ := easy (Z := Z) xt q
  exact ⟨_,r,Nat.le_trans j le⟩
end Plan
end SubsetFT.Path
