import VFTEmulators.Constraints
namespace VFTEmulators.Dual
open Finset
noncomputable section

abbrev Query (V : Type*) (k : ℕ) := Option ((V × V) × Bool × Fin k)
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Graph V} {x y : V}
    {S : Finset V} {k t : ℕ} {X A : SetR V} {F : Finset V}

def findPath (H : Graph V) (F : Finset V) (x y : V) (t : ℕ) := lookup (row H F y t) x

theorem found (h : findPath H F x y t = some S) : Reach H F x y t S :=
  (row_correct H F y t).1 _ _ (lookup_ok h)

theorem find_complete (h : Reach H F x y t S) : ∃ T, findPath H F x y t = some T := by
  obtain ⟨T,m⟩ := (row_correct H F y t).2 _ _ h
  cases e : findPath H F x y t with
  | some a => exact ⟨a,rfl⟩
  | none => exact False.elim (lookup_miss e m)

def probe (H : Graph V) (x y : V) (k : ℕ) (X : SetR V) : Query V k → Option (SetR V)
  | none => (findPath H (faults X x y) x y (2*k-1)).map (internal x y)
  | some (p,b,i) =>
    if p.1 = p.2 ∨ .inr p ∈ X then none else do
      let S ← findPath H (faults X x y) p.1 (dir x y b).1 i.val
      let T ← findPath H (faults X x y) p.2 (dir x y b).2 (k-1-i.val)
      return insert (.inr p) (internal x y (S ∪ T))

def separate (H : Graph V) (x y : V) (k : ℕ) (X : SetR V) := pick (probe H x y k X)

theorem separated (h : separate H x y k X = some A) :
    A ∈ family H x y k ∧ Disjoint A X := by
  obtain ⟨_|⟨p,b,i⟩,eq⟩ := pick_some h
  · obtain ⟨S,hs,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨m,le,path,dis⟩ := found hs
    exact ⟨in_family.mpr (.plain path le),avoids.mpr dis⟩
  simp only [probe] at eq
  split at eq
  · contradiction
  rename_i ok
  simp only [not_or] at ok
  cases hs : findPath H (faults X x y) p.1 (dir x y b).1 i.val with
  | none => simp [hs] at eq
  | some S =>
   cases ht : findPath H (faults X x y) p.2 (dir x y b).2 (k-1-i.val) with
   | none => simp [hs,ht] at eq
   | some T =>
    simp [hs,ht] at eq
    subst A
    obtain ⟨m,l,a,d⟩ := found hs
    obtain ⟨n,r,b',e⟩ := found ht
    exact ⟨in_family.mpr (.pair ok.1 a b' (by omega)),clear_pair.mpr ⟨ok.2,d,e⟩⟩

theorem no_violation (h : separate H x y k X = none) : Cover.hitsAll (family H x y k) X := by
  intro A mem
  by_contra! away
  have dis := disjoint_left.mpr away
  cases in_family.mp mem with
  | plain p le =>
    obtain ⟨T,eq⟩ := find_complete ⟨_,le,p,avoids.mp dis⟩
    have bad := pick_none h none
    simp [probe,eq] at bad
  | @pair p S T m n b ne a c lt =>
    obtain ⟨miss,u,v⟩ := clear_pair.mp dis
    obtain ⟨Q,eq⟩ := find_complete ⟨_,le_rfl,a,u⟩
    obtain ⟨R,eq'⟩ := find_complete (t := k-1-m) ⟨_,by omega,c,v⟩
    have bad := pick_none h (some (p,b,⟨m,by omega⟩))
    simp [probe,ne,miss,eq,eq'] at bad

local notation "N" => Fintype.card V

omit [DecidableEq V] in
theorem query_count (k : ℕ) : Fintype.card (Query V k) = N*N*(2*k)+1 := by
  simp [Query]

/-- Count row entries examined in all the filterMap expansions and the final lookup. -/
def pathWork (H : Graph V) (F : Finset V) (y : V) (t : ℕ) :=
  (∑ i ∈ range t, N * (1+(row H F y i).length)) + (row H F y t).length

def probeWork (H : Graph V) (x y : V) (k : ℕ) (X : SetR V) : Query V k → ℕ
  | none => pathWork H (faults X x y) y (2*k-1)
  | some (p,b,i) =>
    if p.1 = p.2 ∨ .inr p ∈ X then 0 else
      pathWork H (faults X x y) (dir x y b).1 i.val +
      pathWork H (faults X x y) (dir x y b).2 (k-1-i.val)

def searchBound (n k : ℕ) := (n*n*(2*k)+1)*(2*(2*k*(n*(1+n))+n))

theorem search_work (H : Graph V) (x y : V) (k : ℕ) (X : SetR V) :
    ∑ q, probeWork H x y k X q ≤ searchBound N k := by
  have le (u : V) (t : ℕ) (ht : t ≤ 2*k) :
      pathWork H (faults X x y) u t ≤ 2*k*(N*(1+N))+N := by
    apply Nat.add_le_add _ (row_size ..)
    have a := sum_le_sum (s := range t) (fun i _ =>
      Nat.mul_le_mul_left N (Nat.add_le_add_left (row_size H (faults X x y) u i) 1))
    rw [sum_const,card_range,Nat.nsmul_eq_mul] at a
    exact a.trans (Nat.mul_le_mul_right _ ht)
  unfold searchBound
  rw [← query_count,← card_univ,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro (_|⟨p,b,i⟩) _
  · exact (le y _ (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [probeWork]
  split
  · exact Nat.zero_le _
  rw [two_mul]
  exact Nat.add_le_add (le _ _ (by omega)) (le _ _ (by omega))

end
end VFTEmulators.Dual
