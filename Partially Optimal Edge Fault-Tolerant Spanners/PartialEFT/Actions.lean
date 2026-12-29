import PartialEFT.Star
namespace PartialEFT.Suzuki.Return
open Wilson
open scoped Pointwise
variable {K : Type} [Field K] [CharP K 2] [Finite K] (T : Twist K)

noncomputable def op (m : Generator K) : ambient T :=
  ⟨perm T m,Subgroup.subset_closure ⟨m,rfl⟩⟩
noncomputable def reflect (b : Bool) : ambient T := op T (if b then .R else .S)

theorem support_table : ∀ j : Fin 26,
    (∀ x ∈ rho j.val, reflEntry true (slot x) j) ∧
    (∀ x ∈ sigma j.val, reflEntry false (slot x) j) ∧
    (∀ x ∈ long j.val, rootEntry false (slot x) j) ∧
    (∀ x ∈ short j.val, rootEntry true (slot x) j) := by
  unfold reflEntry rootEntry
  decide +kernel

omit [CharP K 2] [Finite K] in
theorem sparse {M : Op} {r : Index → Index → Prop}
    (q : ∀ j : Index, ∀ x ∈ M j.val, r (slot x) j)
    (z : Space K) (y : Index) (ne : move M z y ≠ 0) : ∃ x, z x ≠ 0 ∧ r x y := by
  by_contra h
  exact ne (vanish _ (fun x hx => by
    change z (slot x) = 0
    by_contra e
    exact h ⟨_,e,q y x hx⟩))

theorem short_sparse : Sparse K (op T .X) (rootEntry true) :=
  sparse (M := short) (fun j => (support_table j).2.2.2)

theorem long_sparse : Sparse K (op T .L) (rootEntry false) :=
  sparse (M := long) (fun j => (support_table j).2.2.1)

theorem diag_sparse (i : Bool) {a b s : K} (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) :
    Sparse K (op T (.D a b s ha hb hs)) (rootEntry i) := by
  intro z y ne
  change diagonal T a b s z y ≠ 0 at ne
  exact ⟨y,fun h => ne (by simp [diagonal,h]),.inl rfl⟩

theorem mirror_sparse (b : Bool) : Sparse K (reflect T b) (reflEntry b) := by
  cases b
  · exact sparse (M := sigma) (fun j => (support_table j).2.1)
  · exact sparse (M := rho) (fun j => (support_table j).1)

theorem square (b : Bool) : reflect T b * reflect T b = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  have a (M : Op) (h : ∀ j, inverseTest M M j) : move M (move M z) = z := by
    funext j
    have e := same (atSlot z) (h j)
    rw [flat] at e
    change move M (move M z) j = total (atSlot z) [j.val] at e
    simpa [total,atSlot,slot,Nat.mod_eq_of_lt j.isLt] using e
  cases b
  · exact a sigma fun j => (inverse_table j).2.1
  · exact a rho fun j => (inverse_table j).1

theorem fixed (b : Bool) : reflect T b • origin K b = origin K b := by
  cases b
  · have e := reflTrack (i := 0) (K := K) (by decide) (square T false) (mirror_sparse T false)
    exact root_fixed e
  · exact fixed_one T (reflect T true) one_ne_zero (by
      rw [one_smul]; exact col_fix fun j => (column j).1)

theorem initial_fix (m : Generator K) :
    ∃ i, op T m • origin K i = origin K i := by
  cases m with
  | R => exact ⟨true,fixed T true⟩
  | S => exact ⟨false,fixed T false⟩
  | X => exact ⟨true,fixed_one T _ one_ne_zero (by rw [one_smul]; exact col_fix fun j => (column j).2)⟩
  | L => exact ⟨false,root_fixed (positiveTrack (i := 0) (by decide)
      (by change Positive K false (op T .L); simpa using (Positive.append Positive.one (long_sparse T))))⟩
  | D a b s ha hb hs =>
    obtain ⟨k,hk,e⟩ := diagonal_fix T a b s ha hb hs
    exact ⟨true,fixed_one T _ hk e⟩

theorem generators (g : ambient T) : ProductOf (origin K) g := by
  obtain ⟨r,e⟩ := realization T g
  suffices a : ∀ s, ∃ f : ambient T, ProductOf (origin K) f ∧ ∀ z, f • z = word T s z by
    obtain ⟨f,h,u⟩ := a r
    have eq : f=g := Subtype.ext (Equiv.ext fun z => (u z).trans (e z).symm)
    exact eq ▸ h
  intro s
  induction s using List.reverseRecOn with
  | nil => exact ⟨1,.one,one_smul _⟩
  | append_singleton s m ih =>
    obtain ⟨a,h,k⟩ := ih
    obtain ⟨i,b⟩ := initial_fix T m
    exact ⟨a*op T m,.append i h b,fun z => by rw [mul_smul,k,append]; rfl⟩

end PartialEFT.Suzuki.Return
