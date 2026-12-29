import SubsetFT.Exceptions
namespace SubsetFT.Uniform
variable {n m L a : Nat} {P : Hit.Family n} {R : Hit.V n}

/-- Any contiguous run of at least L vertices in any fixed list is hit. -/
def Spaced (P : Hit.Family n) (L : Nat) (R : Hit.V n) :=
  ∀ p, p ∈ P → ∀ b X c, p = b ++ (X ++ c) → L ≤ X.length → ∃ x, x ∈ R ∧ x ∈ X

theorem consecutive (h : Spaced P L R) {p : Hit.V n} (hp : p ∈ P)
    (b X c : Hit.V n) (u v : Fin n) (eq : p = (b ++ [u]) ++ (X ++ (v :: c)))
    (empty : ∀ x, x ∈ X → x ∉ R) : X.length + 1 ≤ L := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨x,e,g⟩ := h p hp _ X _ eq (by omega)
  exact empty x g e

theorem suffix (h : Spaced P L R) {p : Hit.V n} (hp : p ∈ P)
    (b X : Hit.V n) (eq : p = b ++ X) (len : L ≤ X.length) :
    ∃ x, x ∈ R ∧ x ∈ X := h p hp b X [] (by simpa) len

def windows (L : Nat) (p : Hit.V n) :=
  ((List.range n).map fun i => (p.drop i).take L).filter fun X => decide (L ≤ X.length)

theorem windowBudget (P : Hit.Family n) (L : Nat) :
    (P.flatMap (windows L)).length ≤ P.length*n := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add ih
    unfold windows
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem windowLarge (simple : ∀ p, p ∈ P → p.Nodup) (L : Nat) :
    Hit.Large (P.flatMap (windows L)) L := by
  intro X e
  obtain ⟨p,hp,g⟩ := List.mem_flatMap.mp e
  obtain ⟨m,l⟩ := List.mem_filter.mp g
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact ⟨(List.take_sublist _ _).nodup ((List.drop_sublist _ _).nodup (simple p hp)),
    of_decide_eq_true l⟩

theorem spacing (pos : 0 < L) (simple : ∀ p, p ∈ P → p.Nodup)
    (hits : Hits (P.flatMap (windows L)) R) : Spaced P L R := by
  intro p hp b X c eq len
  have t := (simple p hp).length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [eq,List.length_append,List.length_append,List.length_finRange] at t
  have mem : X.take L ∈ windows L p := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨b.length,List.mem_range.mpr (by omega),?_⟩,?_⟩
    · rw [eq,List.drop_left,List.take_append_of_le_length len]
    · exact decide_eq_true (by rw [List.length_take];omega)
  obtain ⟨x,e,h⟩ := hits _ (List.mem_flatMap.mpr ⟨p,hp,mem⟩)
  exact ⟨x,e,List.take_subset _ _ h⟩

def rounds (n a : Nat) := depth n + height n*(a+1)

theorem capacity (n a : Nat) :
    n^a*(queryCount n + queryCount n*n) ≤ 2^rounds n a := by
  have h : n+1 ≤ 2^height n := Nat.lt_log2_self
  have z : queryCount n ≤ 2^depth n := Nat.le_of_lt Nat.lt_log2_self
  rw [rounds,Nat.pow_add,Nat.pow_mul,Nat.pow_succ]
  have eq : n^a*(queryCount n+queryCount n*n) = queryCount n*(n^a*(n+1)) := by
    rw [Nat.mul_succ (n^a),Nat.mul_add,Nat.mul_add]; ac_rfl
  rw [eq]
  exact Nat.mul_le_mul z (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h)
end SubsetFT.Uniform
