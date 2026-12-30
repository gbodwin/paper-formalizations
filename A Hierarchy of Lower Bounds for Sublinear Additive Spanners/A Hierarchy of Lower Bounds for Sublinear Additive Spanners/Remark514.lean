import Base513
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Finset
open scoped Classical
noncomputable section
namespace Base513
variable {V : Type} {G : Graph V} {γ n : ℕ}

/-- For a shortest path, it suffices to count the clusters of missing-edge
tails. T can be the larger set of all clusters touching the path. -/
theorem cost (E : Edges V) (f : ℕ → V)
    (path : ∀ i, i < n → G.adj (f i) (f (i+1)))
    (opt : Shortest G (f 0) (f n) n) (T : Finset V)
    (cover : ∀ i, i < n → ¬arc E (f i) (f (i+1)) → Access G T γ (f i)) :
    ((range n).filter fun i => ¬arc E (f i) (f (i+1))).card ≤ (2*γ+1)*T.card := by
  let M := (range n).filter fun i => ¬arc E (f i) (f (i+1))
  have sel (i : M) : ∃ c : T, Near G (f i) c γ := by
    obtain ⟨a,b⟩ := mem_filter.mp i.property
    obtain ⟨c,h,p⟩ := cover i (mem_range.mp a) b
    exact ⟨⟨c,h⟩,p⟩
  choose c hc using sel
  have dist (i j : M) (h : c i = c j) : j.val ≤ i.val+2*γ := by
    have li := mem_range.mp (mem_filter.mp i.property).1
    have lj := mem_range.mp (mem_filter.mp j.property).1
    have a : Near G (f 0) (f i) i := ⟨_,piece f path (Nat.zero_le _) li.le,by omega⟩
    have b : Near G (f j) (f n) (n-j) := ⟨_,piece f path lj.le le_rfl,le_rfl⟩
    have p := hc i
    rw [h] at p
    have := shortest_le opt (((a.trans p).trans (hc j).flip).trans b)
    omega
  let code (i : M) : Fin (2*γ+1) × T := (⟨i.val % (2*γ+1),Nat.mod_lt _ (by omega)⟩,c i)
  have inj : Function.Injective code := by
    intro i j e
    have h : c i = c j := congrArg Prod.snd e
    have m : i.val ≡ j.val [MOD 2*γ+1] := congrArg (fun x : Fin (2*γ+1) × T => x.1.val) e
    apply Subtype.ext
    apply m.eq_of_abs_lt
    have a := dist i j h
    have b := dist j i h.symm
    rw [abs_lt]
    omega
  simpa [M] using Fintype.card_le_of_injective code inj
end Base513
end
