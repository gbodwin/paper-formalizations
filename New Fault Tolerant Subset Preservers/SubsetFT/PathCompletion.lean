import SubsetFT.Prepaid
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

namespace Plan
variable {F : Plan n Nat}

theorem hood_cost (F : Plan n Nat) (y : Fin n) (X : Hit.V n) (K B : Nat)
    (nx : X.Nodup) (inj : ∀ i, i ∈ X → ∀ j, j ∈ X → F.d i = F.d j → i = j) :
    (X.map fun x => (F.hood y (3*(K*B*B+1)) x).length).sum ≤
      budget (F.area y).length K B := by
  let L := 3*(K*B*B+1)
  have h := traffic X (F.hood y L) (F.area y) (fun _ _ =>
    ⟨branch_nd.sublist List.filter_sublist,fun _ h => (List.mem_filter.mp h).1⟩)
  apply Nat.le_trans h
  apply sumBound
  intro v _
  have ub := capacity (L := L) nx inj v
  apply Nat.le_trans _ (Nat.le_trans ub (show 2*L+1 ≤ 2*(3*(K*B*B+2))+1 by unfold L;omega))
  unfold loads
  apply (nx.sublist List.filter_sublist).length_le_of_subset
  intro x hx
  obtain ⟨a,b⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨a,decide_eq_true (zone_mem.mpr
    (mem_hood.mp (of_decide_eq_true b)).2)⟩

theorem restricted29 (F : Plan n Nat) (hu : F.w = unit n) (y : Fin n)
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
  obtain ⟨D,l,k⟩ := F.bank hu y S (Nat.mul_pos (Nat.mul_pos pk pb) pb) lo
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
    (fun x hx t ht => F.localJob hu y x t (below x hx) D (k t ht x (below x hx)))
  refine ⟨U ++ D,?_,ok⟩
  have ndB : N ≤ N*B := by simpa using Nat.mul_le_mul_left N (show 1 ≤ B from pb)
  have seed : D.length ≤ 3*(N*K*K*B) := by
    apply Nat.le_trans l
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt lim)
      (show 2*N*B + N ≤ 3*(N*B) by rw [Nat.mul_assoc];omega))
    exact Nat.le_of_eq (by ac_rfl)
  rw [List.length_append]
  have b : U.length + D.length ≤ 87*(1*N*K*K*B) := by
    change U.length ≤ 84*(N*K*K*B) at len
    rw [Nat.one_mul]
    omega
  simpa using Multi.sixth sq hi b

/-- Proposition 29 without a logarithm. The chain condition only
requires that all faults are on the root path to z and below y. -/
theorem proposition29 (F : Plan n Nat) (hu : F.w = unit n) (y z : Fin n)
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
    exact F.restricted29 hu y X V nx nV (fun x hx => (chain x hx).1) inj small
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
