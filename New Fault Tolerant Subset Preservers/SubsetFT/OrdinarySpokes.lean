import SubsetFT.SpokeCount
namespace SubsetFT.ExactSpokes
open Scale Review
variable {n M k : Nat} {d : Bool} {s t i a b v : Fin M} {H : Rel M}

def ordinary (n : Nat) (d : Bool) : Rel M :=
  fun a b => branch n a b ∨ d = false ∧ branch n b a

/-- L963–965 read as ordinary distance preservation. The very tree
of L975 gives a linear-size preserver. Store each parent edge once. -/
theorem ordinaryTree (hs : s.val = 0) (last : i.val+1 = n) (d : Bool) :
    let J := ordinary (M:=M) n d
    (d = false → Symm J) ∧ Sub J (graph n d) ∧
    (∀ t b, Within (graph n d) (weight n) s t b ↔ Within J (weight n) s t b) ∧
    AtMost d J (M-1) := by
  intro J
  have out := (shortestTree hs last d).2
  have sub : Sub J (graph n d) := by
    rintro u v (h|⟨h,e⟩)
    · exact out.1 h
    · exact ((structureOf n M d).2.1 h).1 (out.1 e)
  refine ⟨?_,sub,?_,?_⟩
  · intro no u v h
    exact h.elim (fun e => .inr ⟨no,e⟩) (fun e => .inl e.2)
  · intro t b
    constructor
    · rintro ⟨c,q,le⟩
      have best := (optimum hs last t d).2.1
      exact ⟨_,(out.2 best).mono (fun _ _ e => .inl e),Nat.le_trans (best.2 q) le⟩
    · rintro ⟨_,q,le⟩
      exact ⟨_,q.mono sub,le⟩
  let vs := Comb.tailSet (show M-1 ≤ M by omega)
  let D := vs.map fun v => (parent i v,v)
  have h := Comb.tail_spec (show M-1 ≤ M by omega)
  have record : ∀ u v, branch n u v → (u,v) ∈ D := by
    intro u v e
    have f : tree (graph n d) (parent i) u v := by rwa [parents last d]
    have mem : v ∈ vs := (h.2.2 v).mpr (by unfold branch at e;omega)
    exact List.mem_map.mpr ⟨v,mem,Prod.ext f.2 rfl⟩
  refine ⟨D,?_,by simp [D,vs,h.2.1]⟩
  rintro u v (e|⟨eq,e⟩)
  · exact .inl (record _ _ e)
  · exact .inr ⟨eq,record _ _ e⟩

/-- On the very same instances, ordinary and fault-tolerant distance
preservation separate by an unbounded factor. Take σ=n. No ordinary
Ω(nσ) reading of the opening sentence can hold on this family. -/
theorem separation (d : Bool) (C N : Nat) :
    ∃ (n : Nat) (hn : 0 < n), N < n ∧
      let J := ordinary (M:=n+n) n d
      let s := root hn n
      (d = false → Symm J) ∧ Sub J (graph n d) ∧
      (∀ t b, Within (graph n d) (weight n) s t b ↔ Within J (weight n) s t b) ∧
      AtMost d J (n+n-1) ∧ C*(n+n-1) < n*n ∧
      ∀ H, Preserves (graph n d) H (weight n) (rootPairs s (leaves n n)) (single d true) →
        AtLeast d H (n*n) := by
  let n := N+2*C+1
  have hn : 0 < n := by unfold n;omega
  let i : Fin (n+n) := ⟨n-1,by omega⟩
  obtain ⟨sym,sub,equal,size⟩ :=
    ordinaryTree (s := root hn n) (i := i) rfl (show i.val+1 = n by simp [i];omega) d
  refine ⟨n,hn,by unfold n;omega,sym,sub,equal,size,?_,fun _ pr => (count hn pr).2⟩
  have h := Nat.mul_lt_mul_of_pos_right (show 2*C < n by unfold n;omega) hn
  have z := Nat.mul_le_mul_left C (Nat.sub_le (n+n) 1)
  rw [Nat.mul_assoc,Nat.two_mul] at h
  rw [Nat.mul_add] at z
  omega

end SubsetFT.ExactSpokes
