import SubsetFT.Decide
namespace SubsetFT.Rect

/-- Search distinct arc subsets, trying exclusion first. No full powerset in memory. -/
def seek {α : Type} (ok : List α → Bool) (acc : List α) : List α → Option (List α)
  | [] => if ok acc then some acc else none
  | x::xs => match seek ok acc xs with
    | some D => some D
    | none => seek ok (x::acc) xs

theorem found {α : Type} (ok : List α → Bool) (xs acc : List α) {D : List α}
    (h : seek ok acc xs = some D) : ok D = true := by
  induction xs generalizing acc with
  | nil =>
    simp only [seek] at h
    split at h
    · cases h; assumption
    · contradiction
  | cons x xs ih =>
    rw [seek] at h
    cases e : seek ok acc xs with
    | none => rw [e] at h; exact ih (x::acc) h
    | some y => rw [e] at h; cases h; exact ih acc e

theorem exhaustive {α : Type} (ok : List α → Bool) (xs acc : List α)
    (miss : seek ok acc xs = none) {D : List α} (sub : D.Sublist xs) :
    ok (D.reverse ++ acc) ≠ true := by
  induction sub generalizing acc with
  | slnil => simpa [seek] using miss
  | cons _ _ ih =>
    rw [seek] at miss
    cases e : seek ok acc _ with
    | none => exact ih acc e
    | some y => rw [e] at miss; contradiction
  | cons_cons x _ ih =>
    rw [seek] at miss
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih (x::acc)
    cases e : seek ok acc _ with
    | none => rw [e] at miss; exact miss
    | some y => rw [e] at miss; contradiction

variable {n : Nat}
def candidates (g : Matrix n) : Edges n :=
  (cross (List.finRange n) (List.finRange n)).filter fun e => g e.1 e.2

theorem candidates_nd (g : Matrix n) : (candidates g).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  unfold cross List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    exact fun h e => h (congrArg Prod.snd e)
  · apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a b h e he f hf eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact h (congrArg Prod.fst eq)

def accept (dir : Bool) (g : Matrix n) (S T : Hit.V n) (D : Edges n) :=
  decide (D.length^3 ≤ cap dir n (S.length*T.length)) && test g S T D

def output (dir : Bool) (g : Matrix n) (S T : Hit.V n) : Edges n :=
  (seek (accept dir g S T) [] (candidates g)).getD []

theorem checked {dir : Bool} (g : Matrix n) (mode : Mode dir (rel g) (unit n))
    (simple : ∀ x, ¬rel g x x) (S T : Hit.V n) (ndS : S.Nodup) (ndT : T.Nodup) :
    accept dir g S T (output dir g S T) = true := by
  unfold output
  cases e : seek (accept dir g S T) [] (candidates g) with
  | some D => exact found _ _ _ e
  | none =>
    obtain ⟨D,len,pr⟩ := rect_bound mode simple S T ndS ndT
    let M := (candidates g).filter fun e => D.contains e
    have inc : M.Sublist (candidates g) := List.filter_sublist
    have nd := (candidates_nd g).sublist inc
    have le : M.length ≤ D.length :=
      nd.length_le_of_subset (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
    have eq : keep (rel g) M.reverse = keep (rel g) D := by
      funext a b
      apply propext
      simp [keep,M,candidates,cross_mem,rel]; exact fun h _ => h
    apply False.elim
    apply exhaustive _ _ _ e inc
    rw [List.append_nil,accept,Bool.and_eq_true,decide_eq_true_eq,List.length_reverse,
      test_iff,eq]
    exact ⟨Nat.le_trans (Nat.pow_le_pow_left le _) len,pr⟩

def result (dir : Bool) (g : Matrix n) (S T : Hit.V n) : Matrix n :=
  let D := output dir g S T
  fun x y => g x y && (D.contains (x,y) || (!dir && D.contains (y,x)))

def Guarantee (dir : Bool) (g : Matrix n) (S T : Hit.V n) :=
  let H := rel (result dir g S T)
  (dir = false → Symm H) ∧
  Covers dir H (output dir g S T) ∧
  (output dir g S T).length^3 ≤ cap dir n (S.length*T.length) ∧
  Preserves (rel g) H (unit n) (productPairs S T) (single dir true)

theorem compute {dir : Bool} (g : Matrix n) (mode : Mode dir (rel g) (unit n))
    (simple : ∀ x, ¬rel g x x) (S T : Hit.V n) (ndS : S.Nodup) (ndT : T.Nodup) :
    Guarantee dir g S T := by
  have e := checked g mode simple S T ndS ndT
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,test_iff] at e
  let H := rel (result dir g S T)
  let D := output dir g S T
  have desc : ∀ a b, H a b ↔ rel g a b ∧ ((a,b) ∈ D ∨ dir = false ∧ (b,a) ∈ D) := by
    intro a b; simp [H,rel,result,D]
  refine ⟨?_,fun _ _ h => ((desc _ _).mp h).2,e.1,
    preserves_of_route (fun _ _ h => ((desc _ _).mp h).1) ?_⟩
  · intro hd a b h
    obtain ⟨g',k⟩ := (desc _ _).mp h
    apply (desc _ _).mpr
    refine ⟨(mode.2 hd).1 g',?_⟩
    rcases k with h|⟨_,h⟩
    · exact .inr ⟨hd,h⟩
    · exact .inl h
  · intro f hf s t h b w
    have hf' : single true true f := by cases f <;> simp [single] at *
    obtain ⟨_,z,le⟩ := (e.2.2 f hf' s t h b).mp w
    exact ⟨_,z.mono (fun _ _ j => ⟨(desc _ _).mpr ⟨j.1.1,.inl j.1.2⟩,j.2⟩),le⟩

/-- Theorem 34. Unit arcs, labels in topological order, arbitrary terminal overlap. -/
theorem theorem34 (g : Matrix n) (ord : Forward (rel g)) (S T : Hit.V n)
    (ndS : S.Nodup) (ndT : T.Nodup) : Guarantee true g S T :=
  compute g ⟨fun _ => ord,by simp⟩ (fun _ e => Nat.lt_irrefl _ (ord e)) S T ndS ndT

/-- Theorem 23. Unit undirected edges with vertices labeled by Fin n. -/
theorem theorem23 (g : Matrix n) (sym : Symm (rel g)) (simple : ∀ x, ¬rel g x x)
    (S T : Hit.V n) (ndS : S.Nodup) (ndT : T.Nodup) : Guarantee false g S T :=
  compute g ⟨by simp,fun _ => ⟨sym,fun _ _ => rfl⟩⟩ simple S T ndS ndT
end SubsetFT.Rect
