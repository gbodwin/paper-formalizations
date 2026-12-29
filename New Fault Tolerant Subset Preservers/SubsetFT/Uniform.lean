import SubsetFT.Paper14
namespace SubsetFT.Uniform
variable {α : Type} {U R : List α} {m n : Nat}

/-- One ticket per increasing sublist, including the empty draw. -/
def draws : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _+1 => []
  | z::U, k+1 => draws U (k+1) ++ (draws U k).map (z :: ·)

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n (k+1) + bin n k

theorem total (U : List α) (m : Nat) : (draws U m).length = bin U.length m := by
  induction U generalizing m with
  | nil => cases m <;> simp [draws,bin]
  | cons x U ih => cases m <;> simp [draws,bin,ih]

theorem positive (h : m ≤ n) : 0 < bin n m := by
  induction n generalizing m with
  | zero => have : m = 0 := by omega
            simp [this,bin]
  | succ n ih =>
    cases m with
    | zero => simp [bin]
    | succ m => rw [bin]; have := ih (m:=m) (by omega); omega

theorem mem : R ∈ draws U m ↔ R.Sublist U ∧ R.length = m := by
  induction U generalizing R m with
  | nil =>
    cases m <;> cases R <;> simp [draws]
  | cons x U ih =>
    cases m with
    | zero => cases R <;> simp [draws]
    | succ m =>
      rw [draws,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
      constructor
      · rintro (⟨h,e⟩|⟨r,h,rfl⟩)
        · exact ⟨.inl h,e⟩
        exact ⟨.inr ⟨r,rfl,(ih.mp h).1⟩,by simp [(ih.mp h).2]⟩
      rintro ⟨(h|⟨r,rfl,h⟩),e⟩
      · exact .inl ⟨h,e⟩
      exact .inr ⟨r,ih.mpr ⟨h,by simpa using e⟩,rfl⟩

theorem distinct (h : U.Nodup) (k : Nat) : (draws U k).Nodup := by
  induction U generalizing k with
  | nil => cases k <;> simp [draws]
  | cons x U ih =>
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp h
    cases k with
    | zero => simp [draws]
    | succ k =>
      rw [draws,List.nodup_append]
      refine ⟨ih nd _,?_,?_⟩
      · have aux : ∀ l : List (List α), l.Nodup → (l.map (x :: ·)).Nodup := by
          intro l
          induction l with
          | nil => simp
          | cons y l rec =>
            intro q
            obtain ⟨a,b⟩ := List.nodup_cons.mp q
            simpa using And.intro a (rec b)
        exact aux _ (ih nd _)
      intro a ha b hb eq
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
      subst a
      exact hx ((mem.mp ha).1.subset List.mem_cons_self)

theorem retain (p : α → Bool) (U : List α) (k : Nat) :
    (draws U k).filter (fun R => R.all p) = draws (U.filter p) k := by
  induction U generalizing k with
  | nil => cases k <;> simp [draws]
  | cons x U ih =>
    cases k with
    | zero => simp [draws]
    | succ k =>
      rw [draws,List.filter_append,List.filter_map,ih]
      cases e : p x <;> simp [Function.comp_def,e,ih,draws]

theorem canonical [DecidableEq α] (h : U.Nodup) (e : R.Sublist U) :
    U.filter (fun x => decide (x ∈ R)) = R := by
  induction e with
  | slnil => rfl
  | @cons l l' a e ih =>
    obtain ⟨ha,q⟩ := List.nodup_cons.mp h
    have no : a ∉ l := fun g => ha (e.subset g)
    simp [no,ih q]
  | @cons_cons l l' a e ih =>
    obtain ⟨ha,q⟩ := List.nodup_cons.mp h
    have id : l'.filter (fun x => decide (x ∈ a::l)) = l'.filter (fun x => decide (x ∈ l)) := by
      apply List.filter_congr
      intro x hx
      have ne : x ≠ a := by rintro rfl; contradiction
      simp [ne]
    rw [List.filter_cons_of_pos (by simp),id,ih q]

/-- A set given in any order has exactly one ticket. -/
theorem uniform [DecidableEq α] (h : U.Nodup) (nd : R.Nodup) (sub : R ⊆ U) :
    ∃ D, D ∈ draws U R.length ∧ (∀ x, x ∈ D ↔ x ∈ R) ∧
      ∀ E, E ∈ draws U R.length → (∀ x, x ∈ E ↔ x ∈ R) → E = D := by
  let D := U.filter (fun x => decide (x ∈ R))
  have same : ∀ x, x ∈ D ↔ x ∈ R := by
    intro x
    simp [D]; exact fun a => sub a
  have sl : D.Sublist U := List.filter_sublist
  refine ⟨D,mem.mpr ⟨sl,Nat.le_antisymm ((sl.nodup h).length_le_of_subset
    (fun _ t => (same _).mp t)) (nd.length_le_of_subset (fun _ t => (same _).mpr t))⟩,same,?_⟩
  intro E he eh
  calc
    E = _ := (canonical h (mem.mp he).1).symm
    _ = D := by apply List.filter_congr; intro x _; simp [eh]
end SubsetFT.Uniform
