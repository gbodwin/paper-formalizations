import EpicFail.ListBuild
namespace EpicFail.Work
open Search
variable {V : Type} [LinearOrder V] {xs : List V} {A : List (Sym2 V)} {cmp : Comparator V}
  {w : Weight V} {k f h b : ℕ}

/-- The executable program accepts an unsorted list, a weight comparator,
and a full list of vertices. It returns a duplicate-free edge list. -/
def construct (cmp : Comparator V) (xs : List V) (k f : ℕ) (A : List (Sym2 V)) :=
  let L := order cmp A
  let r := traverse xs k f L.1
  (r.1,L.2+r.2+1)

def total (n m : ℕ) := (1+m*(m+2))+(1+m*edgeCost n m)+1

/-- In particular the bound on iterations does not depend on the magnitude
of the integer parameters or of the weights. -/
theorem polynomial (n m : ℕ) :
    let row := (n+1)+2+((n+1)*((m+1)+(m+1)+1+1)+1)
    let walk := 1+n*(n*row+1)+(n+1)+n+2
    let checkBound := walk+2+m*(walk+1)
    let roundBound := checkBound+2*(m+m)+(1+(m+m)*(m+m+2))+5
    total n m = (1+m*(m+2)) + (1+m*((1+(m+1)*roundBound+m+2)+m+5)) + 1 := rfl

variable (full : ∀ x, x ∈ xs) (hs : ∀ x, s(x,x) ∉ A.toFinset)
  (nd : A.Nodup) (hc : ∀ a ∈ A, ∀ b ∈ A, cmp a b = true ↔ w b ≤ w a)

include full hs nd hc in
theorem end_to_end (hk : 0 < k) (f : ℕ) :
    let r := construct cmp xs k f A
    r.1.Nodup ∧ r.2 ≤ total xs.length A.length ∧
    r.1.toFinset ⊆ A.toFinset ∧ EFT A.toFinset r.1.toFinset w f (2*k-1) ∧
    ∃ ρ B, Set.InjOn ρ (r.1.toFinset : Set _) ∧ Double r.1.toFinset ρ k B ∧
      B.card ≤ (2*k-1)*f*r.1.length := by
  obtain ⟨perm,cs⟩ := order_spec cmp A
  let L := (order cmp A).1
  have hL : L.toFinset = A.toFinset := by ext; simp only [L,List.mem_toFinset,perm.mem_iff]
  have no : L.Nodup := perm.nodup_iff.mpr nd
  have simple : ∀ x, s(x,x) ∉ L := fun x hx => hs x (List.mem_toFinset.mpr (perm.mem_iff.mp hx))
  obtain ⟨eq,ded,_,cap⟩ := traverse_spec full k f hk simple no perm.length_eq.le
  rw [perm.length_eq] at cap
  obtain ⟨sub,eft,hi,B,hd,hb⟩ := algorithm_two full hs hL no (sorted hc) hk f
  refine ⟨ded,Nat.add_le_add_right (Nat.add_le_add cs cap) 1,?_⟩
  unfold L at ded eq
  simp only [construct,← List.toFinset_card_of_nodup ded,eq]
  exact ⟨sub,eft,_,B,hi,hd,hb⟩

variable [Fintype V]

include full hs nd hc in
theorem odd (budget : Odd.Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    let r := construct cmp xs (2*h+1) f A
    r.2 ≤ total xs.length A.length ∧ r.1.Nodup ∧ r.1.toFinset ⊆ A.toFinset ∧
    EFT A.toFinset r.1.toFinset w f (2*(2*h+1)-1) ∧
    r.1.length ≤ Odd.polyFactor h * ((2*(2*h+1)-1)*b) := by
  obtain ⟨no,le,sub,eft,ρ,B,hi,hd,hb⟩ := end_to_end full hs nd hc (by omega : 0 < 2*h+1) f
  rw [← List.toFinset_card_of_nodup no] at hb
  refine ⟨le,no,sub,eft,?_⟩
  rw [← List.toFinset_card_of_nodup no]
  exact Odd.poly_sparsity (fun x hx => hs x (sub hx)) hi hd hb (scale (by omega) (by omega) budget)

include full hs nd hc in
theorem five (budget : Three.Budget (Fintype.card V) f b) :
    let r := construct cmp xs 3 f A
    r.2 ≤ total xs.length A.length ∧ r.1.Nodup ∧ r.1.toFinset ⊆ A.toFinset ∧
    EFT A.toFinset r.1.toFinset w f 5 ∧ r.1.length ≤ 48*(5*b) := by
  obtain ⟨no,le,sub,eft,ρ,B,hi,hd,hb⟩ := end_to_end full hs nd hc (by decide : 0 < 3) f
  rw [← List.toFinset_card_of_nodup no] at hb
  refine ⟨le,no,sub,eft,?_⟩
  rw [← List.toFinset_card_of_nodup no]
  apply Three.theorem_four_one (fun x hx => hs x (sub hx)) hi hd hb
  obtain ⟨base,a,d⟩ := budget
  refine ⟨base.trans (Nat.pow_le_pow_left (by omega) _),?_,?_⟩
  · change _ * (5*f)^3 ≤ _
    rw [mul_pow,mul_pow,mul_left_comm]; exact Nat.mul_le_mul (by decide) a
  · change _ * (5*f) ≤ _
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ d

include full hs nd hc in
theorem three (hf : 0 < f) :
    let r := construct cmp xs 2 f A
    r.2 ≤ total xs.length A.length ∧ r.1.Nodup ∧ r.1.toFinset ⊆ A.toFinset ∧
    EFT A.toFinset r.1.toFinset w f 3 ∧ r.1.length^2 ≤ 240*(Fintype.card V)^3*(3*f) := by
  obtain ⟨no,le,sub,eft,ρ,B,hi,hd,hb⟩ := end_to_end full hs nd hc (by decide : 0 < 2) f
  rw [← List.toFinset_card_of_nodup no] at hb
  obtain ⟨J,hJ,hsize,hrow⟩ := Three.prune_rows hb
  have size := Two.sparse_bound (fun x hx => hs x (sub hx)) hi hd hJ hrow (by omega)
  refine ⟨le,no,sub,eft,?_⟩
  rw [← List.toFinset_card_of_nodup no]
  refine (Nat.pow_le_pow_left hsize 2).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ size).trans (by apply le_of_eq; change 2^2*(60*_* (3*f)) = _; ring)

end EpicFail.Work
