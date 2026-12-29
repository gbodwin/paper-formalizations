import SubsetFT.Sampling
namespace SubsetFT.LongEscape
open Rect Transfer
variable {l k : Nat}

/-- A family at the exact printed balancing scale for a singleton target.
All raw interior arcs are forced, but none needs to be purchased. -/
theorem obstruction (C r : Nat) (hr : 2 ≤ r) :
    let l := r^3
    let L := r^2
    let k := C*l^2+L+2
    Best (arc l k) (unit _) (node l k 0) (node l k 3) 3 ∧
    Best (fail l k) (unit _) (node l k 0) (node l k 3) (k+2) ∧
    (∃ p, good l k p) ∧
    ∀ p, good l k p →
      let B := region l k p
      run (tree (arc l k) p) l ∧ node l k 3 ∈ B ∧ B.length = l ∧ B.length^2 = L^3 ∧
      (middle l k).Nodup ∧ L ≤ (middle l k).length ∧
      (∀ W, W ⊆ B → ∀ x, x ∈ W → x ∉ middle l k) ∧
      (raw l k).Nodup ∧ C*B.length^2 < (raw l k).length*L ∧
      (∀ H, Sub H (fail l k) → ∀ d, Walk H (unit _) (node l k 0) (node l k 3) d →
       ∀ e, e ∈ raw l k → H e.1 e.2) ∧
      (∀ e, e ∈ raw l k → tree (arc l k) p e.1 e.2) := by
  intro l L k
  have hl : 3 ≤ l := Nat.le_trans (by decide : 3 ≤ 2^3) (Nat.pow_le_pow_left hr _)
  have hL : 0 < L := Nat.pow_pos (by omega)
  have hk : 2 ≤ k := by unfold k;omega
  refine ⟨spine hl hk hl,bypass hl k,makeTree (positive _) _,?_⟩
  intro p out B
  have n : B.length = l := population hl hk out
  obtain ⟨size,nd,h⟩ := miss hl hk out
  obtain ⟨nd',a,b,z⟩ := arcs hl hk out
  refine ⟨trunk hl hk out,?_,n,?_,nd,?_,h,nd',?_,b,z⟩
  · exact (region_iff hl hk out).mpr (by rw [val (by omega)];omega)
  · rw [n];unfold l L;rw [← Nat.pow_mul,← Nat.pow_mul]
  · rw [size];unfold k;omega
  rw [n,a]
  exact Nat.lt_of_lt_of_le (by unfold k;omega) (Nat.le_mul_of_pos_right k hL)

theorem chain (hl : 3 ≤ l) (k : Nat) :
    Walk (fail l k) (unit _) (node l k (l+1)) (node l k (l+1+k)) k ∧
    (∀ i, i ≤ k → node l k (l+1+i) ∈ middle l k) ∧
    (∀ i, i < k → (node l k (l+1+i),node l k (l+1+(i+1))) ∈ raw l k) := by
  have avoid : ∀ i, i ≤ l+k+1 → i ≠ 2 → node l k i ≠ node l k 2 :=
    fun _ hi ne e => ne (inj hi (by omega) e)
  refine ⟨?_,fun i h => List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,
    fun i h => List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩⟩
  simpa using Code.chain (j:=0) (s:=node l k (l+1)) (H:=fail l k) (d:=0)
    (fun i => node l k (l+1+i)) .nil (Nat.zero_le k) (fun i _ h =>
      ⟨arc.outer _ h,avoid _ (by omega) (by omega),avoid _ (by omega) (by omega)⟩)
end SubsetFT.LongEscape
