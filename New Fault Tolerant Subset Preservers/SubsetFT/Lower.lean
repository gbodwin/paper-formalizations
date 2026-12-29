import SubsetFT.Comb

namespace SubsetFT.Comb
variable {n k : Nat}

def tailSet (h : k ≤ n) : List (Fin n) :=
  (List.finRange k).map fun j => ⟨n-k+j.val, by omega⟩

theorem tail_spec (h : k ≤ n) :
    (tailSet h).Nodup ∧ (tailSet h).length = k ∧
    ∀ a : Fin n, a ∈ tailSet h ↔ n-k ≤ a.val := by
  refine ⟨?_, by simp [tailSet], ?_⟩
  · unfold tailSet List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange k)
    intro a b hne he
    exact hne (Fin.ext (by simpa using congrArg Fin.val he))
  · intro a
    simp only [tailSet,List.mem_map,List.mem_finRange,true_and,Fin.ext_iff]
    constructor
    · rintro ⟨b,hb⟩
      omega
    · intro ha
      exact ⟨⟨a.val-(n-k),by omega⟩,by simp; omega⟩

def row (a : Fin (n/2)) : Fin n := ⟨a.val,by omega⟩
def col (h : k ≤ n) (b : Fin k) : Fin n := ⟨n-k+b.val, by omega⟩
def grid (h : k ≤ n) : Edges n :=
  (List.finRange (n/2)).flatMap fun a => (List.finRange k).map fun b => (row a, col h b)

theorem grid_spec (h : k ≤ n) : (grid h).Nodup ∧ (grid h).length = n/2*k := by
  constructor
  · unfold grid List.Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_finRange k)
      intro b c hne he
      exact hne (Fin.ext (by simpa [col] using congrArg (fun e => e.2.val) he))
    · apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro a b hne x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      intro he
      exact hne (Fin.ext (congrArg (fun e => e.1.val) he))
  · unfold grid
    have aux : ∀ l : List (Fin (n/2)),
        (l.flatMap fun a => (List.finRange k).map fun b => (row a, col h b)).length =
        l.length * k := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [ih,Nat.add_mul,Nat.add_comm]
    rw [aux]
    simp

def normEdge (e : Fin n × Fin n) := if e.1.val ≤ e.2.val then e else e.swap

theorem count {s : Fin n} {d v : Bool} {P H : Rel n}
    (hs : s.val = 0) (hk : k ≤ n)
    (hp : ∀ t, t ∈ tailSet hk → P s t)
    (pr : Preserves (graph n d) H weight P (single d v)) :
    AtLeast d H (n/2 * min k (n/2)) := by
  let m := min k (n/2)
  have hm : m ≤ n := by unfold m; omega
  intro L cov
  have sub : grid hm ⊆ L.map normEdge := by
    intro e he
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    have ht : n/2 ≤ (col hm b).val := by simp [col,m]; omega
    have hi : (row a).val < n/2 := a.isLt
    have hmem : col hm b ∈ tailSet hk :=
      ((tail_spec hk).2.2 _).mpr (by simp [col,m]; omega)
    rcases cov (forced hs hi ht pr (hp _ hmem)) with h|⟨_,h⟩
    · exact List.mem_map.mpr ⟨_,h,by simp [normEdge,show (row a).val ≤ (col hm b).val by omega]⟩
    · exact List.mem_map.mpr ⟨_,h,by simp [normEdge,show ¬ (col hm b).val ≤ (row a).val by omega]⟩
  have h := (grid_spec hm).1.length_le_of_subset sub
  rwa [(grid_spec hm).2,List.length_map] at h

theorem scale (hn : 2 ≤ n) (hk : k ≤ n) :
    n*k ≤ 9*(n/2*min k (n/2)) := by
  have h := Nat.mul_le_mul (show n ≤ 3*(n/2) by omega)
    (show k ≤ 3*min k (n/2) by omega)
  rw [Nat.mul_mul_mul_comm] at h
  exact h

/-- Theorem 35. Every listing covering the preserver, in either fault model,
has length at least n*k/9. The same construction works in all four cases. -/
theorem theorem35 (hn : 2 ≤ n) (hk : k ≤ n) (d : Bool) :
    ∃ (G : Rel n) (w : Cost n Nat) (s : Fin n) (S : List (Fin n)),
      (d = true → Forward G) ∧ (d = false → Symm G) ∧ (∀ a, ¬G a a) ∧
      (∀ a b, w a b = w b a ∧ 0 < w a b ∧ w a b ≤ 4*n) ∧
      S.Nodup ∧ S.length = k ∧
      ∀ (v : Bool) H, Preserves G H w (rootPairs s S) (single d v) →
        ∀ L, Covers d H L → n*k ≤ 9*L.length := by
  obtain ⟨a,b,c,e⟩ := geometry n d
  refine ⟨graph n d,weight,⟨0,by omega⟩,tailSet hk,a,b,c,e,(tail_spec hk).1,
    (tail_spec hk).2.1,?_⟩
  intro v H pr L cov
  have h := count (s := ⟨0,by omega⟩) rfl hk (fun _ ht => ⟨rfl,ht⟩) pr L cov
  exact Nat.le_trans (scale hn hk) (Nat.mul_le_mul_left 9 h)

/-- The unconditional weighted lower halves of Theorems 3 and 6. -/
theorem subset_lower (hk' : 2 ≤ k) (hk : k ≤ n) (d : Bool) :
    ∃ (G : Rel n) (w : Cost n Nat) (S : List (Fin n)),
      (d = true → Forward G) ∧ (d = false → Symm G) ∧ (∀ a, ¬G a a) ∧
      (∀ a b, w a b = w b a ∧ 0 < w a b ∧ w a b ≤ 4*n) ∧
      S.Nodup ∧ S.length = k ∧
      ∀ (v : Bool) H, Preserves G H w (productPairs S S) (single d v) →
        ∀ L, Covers d H L → n*k ≤ 18*L.length := by
  let s : Fin n := ⟨0,by omega⟩
  have h : k-1 ≤ n := by omega
  obtain ⟨a,b,c,e⟩ := geometry n d
  obtain ⟨nd,ln,mem⟩ := tail_spec h
  refine ⟨graph n d,weight,s :: tailSet h,a,b,c,e,
    List.nodup_cons.mpr ⟨?_,nd⟩,by simp [ln]; omega,?_⟩
  · rw [mem]
    simp [s]; omega
  · intro v H pr L cov
    have h1 := count (s := s) rfl h (fun _ ht =>
      ⟨List.mem_cons_self, List.mem_cons_of_mem _ ht⟩) pr L cov
    have h2 := scale (by omega) h
    have h3 := Nat.mul_le_mul_left n (show k ≤ (k-1)*2 by omega)
    rw [← Nat.mul_assoc] at h3
    omega
end SubsetFT.Comb
