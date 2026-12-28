import RestorableShortestPaths.CoreSampling

/-!
# Sample size and high-degree coverage

The upper tail is applied to consecutive buckets of at most d IDs. No
vertex needs to compute its bucket. For lower tails, choose f+1 disjoint
blocks of dk neighbors at any vertex of sufficiently high degree. One
sample from each block gives enough distinct neighbors to survive f faults.
-/

namespace RestorableShortestPaths.Distributed.Sample

open Cluster

variable {n d k f M : Nat} {A N : Finset (Fin n)} {a : Mask n d}

def deficient (d f : Nat) (N : Finset (Fin n)) : Finset (Mask n d) :=
  Finset.univ.filter fun a => (N ∩ centers a).card ≤ f

theorem deficient_tail (hd : 2 ≤ d) (hN : (f+1)*(d*k) ≤ N.card) :
    (deficient d f N).card * 2^k ≤ (f+1)*d^n := by
  induction f generalizing N with
  | zero =>
    obtain ⟨A,hA,hl⟩ := Finset.exists_subset_card_eq (show d*k ≤ N.card by simpa using hN)
    have hsub : deficient d 0 N ⊆ misses d A := by
      intro a ha
      have hc := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mpr ?_⟩
      intro x hx hy
      have hp : 0 < (N ∩ centers a).card :=
        Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hA hx,hy⟩⟩
      omega
    rw [Nat.zero_add,Nat.one_mul]
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans (miss_tail hd hl)
  | succ f ih =>
    rw [Nat.succ_mul] at hN
    obtain ⟨A,hA,hl⟩ := Finset.exists_subset_card_eq (show d*k ≤ N.card by omega)
    have hsize : (f+1)*(d*k) ≤ (N \ A).card := by
      rw [Finset.card_sdiff_of_subset hA,hl]
      omega
    have hsub : deficient d (f+1) N ⊆ misses d A ∪ deficient d f (N \ A) := by
      intro a ha
      rw [Finset.mem_union]
      by_cases hh : Disjoint A (centers a)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hh
      have hlt : (N \ A) ∩ centers a ⊂ N ∩ centers a := by
        have hle : (N \ A) ∩ centers a ⊆ N ∩ centers a := by
          intro y h
          obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp h
          exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h₁).1,h₂⟩
        exact (Finset.ssubset_iff_of_subset hle).mpr ⟨x,
          Finset.mem_inter.mpr ⟨hA hx,hy⟩,fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2 hx⟩
      have hcard := Finset.card_lt_card hlt
      have hbound := (Finset.mem_filter.mp ha).2
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    have h := Nat.mul_le_mul_right (2^k)
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    rw [Nat.add_mul] at h
    have h₁ := miss_tail hd hl
    have h₂ := ih hsize
    rw [Nat.succ_mul (f+1)]
    omega

def bucket (d n i : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun x => x.val / d = i

theorem bucket_size (hd : 0 < d) (n i : Nat) : (bucket d n i).card ≤ d := by
  let f := fun x : Fin n => x.val % d
  apply Nat.le_trans _ (Finset.card_range d).le
  apply Finset.card_le_card_of_injOn f
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hd)
  · intro x hx y hy he
    have h₁ : x.val/d = i := (Finset.mem_filter.mp hx).2
    have h₂ : y.val/d = i := (Finset.mem_filter.mp hy).2
    have h := Nat.mod_add_div x.val d
    rw [h₁] at h
    have h' := Nat.mod_add_div y.val d
    rw [h₂] at h'
    unfold f at he
    exact Fin.ext (by omega)

theorem center_size (hd : 0 < d) (hm : n ≤ M*d)
    (h : ∀ i < M, (bucket d n i ∩ centers a).card ≤ k) :
    (centers a).card ≤ M*k := by
  have cover : centers a ⊆ (Finset.range M).biUnion (fun i => bucket d n i ∩ centers a) := by
    intro x hx
    have hlt := (Nat.div_lt_iff_lt_mul hd).mpr (x.isLt.trans_le hm)
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr hlt,
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hx⟩⟩
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Finset.range M, k := Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = _ := by simp

theorem union_bound {α β : Type*} [DecidableEq β] (I : Finset α) (E : α → Finset β)
    {r z : Nat} (h : ∀ i ∈ I, (E i).card*r ≤ z) :
    (I.biUnion E).card * r ≤ I.card*z := by
  apply (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ I, z := Finset.sum_le_sum h
    _ = _ := by simp

def Enough (G : Graph (Fin n)) (f d k M : Nat) (C : Finset (Fin n)) : Prop :=
  C.card ≤ M*k ∧ ∀ x, (f+1)*(d*k) ≤ (neighbors G x).card →
    f+1 ≤ (neighbors G x ∩ C).card

theorem sample_tail (G : Graph (Fin n)) (hd : 2 ≤ d) (hm : n ≤ M*d) (f k : Nat) :
    let bad := fun a : Mask n d => ¬ Enough G f d k M (centers a)
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * 2^k ≤ (M+n*(f+1))*d^n := by
  intro bad _
  classical
  let high : Finset (Fin n) := Finset.univ.filter fun x => (f+1)*(d*k) ≤ (neighbors G x).card
  let bins := (Finset.range M).biUnion (fun i => overloaded d k (bucket d n i))
  let missed := high.biUnion (fun x => deficient d f (neighbors G x))
  have hsub : Finset.univ.filter bad ⊆ bins ∪ missed := by
    intro a ha
    by_contra hnot
    have h₀ := (Finset.mem_filter.mp ha).2
    apply h₀
    constructor
    · apply center_size (by omega) hm
      intro i hi
      by_contra! hbad
      exact hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨_,Finset.mem_range.mpr hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩⟩)))
    · intro x hx
      by_contra! hbad
      exact hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩)))
  have hb : bins.card*2^k ≤ M*d^n := by
    simpa only [Finset.card_range,bins] using union_bound (Finset.range M)
      (fun i => overloaded d k (bucket d n i))
      (fun i _ => load_tail (bucket_size (show 0 < d by omega) n i) k)
  have hm' : missed.card*2^k ≤ n*((f+1)*d^n) := by
    have hhigh : high.card ≤ n := by simpa using high.card_le_univ
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ hhigh)
    exact union_bound high _ (fun x hx => deficient_tail hd (Finset.mem_filter.mp hx).2)
  apply (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))).trans
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc n]
  exact Nat.add_le_add hb hm'

end RestorableShortestPaths.Distributed.Sample
