import SubsetFT.Rate
namespace SubsetFT.Rect
variable {n : Nat} {G : Rel n} {s t : Fin n}
abbrev Matrix (n : Nat) := Fin n → Fin n → Bool
def rel (g : Matrix n) : Rel n := fun x y => g x y = true

/-- Boolean frontier after at most k arcs, including the initial vertex. -/
def frontier (g : Matrix n) (s : Fin n) : Nat → Hit.V n
  | 0 => [s]
  | k+1 =>
    let prev := frontier g s k
    (List.finRange n).filter fun t => prev.contains t || prev.any (fun x => g x t)

theorem frontier_spec (g : Matrix n) (s t : Fin n) (k : Nat) :
    t ∈ frontier g s k ↔ Within (rel g) (unit n) s t k := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro h; simp [frontier] at h; subst t; exact ⟨_,.nil,Nat.le_refl _⟩
    · rintro ⟨_,p,h⟩
      cases p with
      | nil => exact List.mem_cons_self
      | step _ _ => simp [unit] at h
  | succ k ih =>
    simp only [frontier,List.mem_filter,List.mem_finRange,true_and,Bool.or_eq_true,
      List.contains_iff_mem,List.any_eq_true]
    constructor
    · rintro (h|⟨x,h,e⟩)
      · obtain ⟨_,q,l⟩ := (ih _).mp h
        exact ⟨_,q,Nat.le_succ_of_le l⟩
      · obtain ⟨_,q,l⟩ := (ih _).mp h
        exact ⟨_,.step q e,Nat.succ_le_succ l⟩
    · rintro ⟨_,p,h⟩
      cases p with
      | nil => exact .inl ((ih _).mpr ⟨_,.nil,Nat.zero_le _⟩)
      | step q e => exact .inr ⟨_,(ih _).mpr ⟨_,q,Nat.le_of_succ_le_succ h⟩,e⟩

theorem finite_length {a} (p : Best G (unit n) s t a) : a ≤ n := by
  have pos : Positive G (refineCost (unit n)) := fun _ _ _ z => Nat.not_succ_le_zero 0 z.1
  rcases interior pos (raiseBest p) with ⟨_,e⟩|⟨_,D,nd,len,inside⟩
  · have h : a = 0 := congrArg Refined.hops e
    omega
  have nd' : (s::D).Nodup := List.nodup_cons.mpr ⟨fun h => (inside s h).1 rfl,nd⟩
  have le := nd'.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_cons,List.length_finRange,len] at le
  exact le

def localFault (x : Option (Fin n)) : Fault n := x.elim .ok Fault.vertex
def deleteVertex (g : Matrix n) (x : Option (Fin n)) : Matrix n :=
  fun a b => g a b && (x != some a && x != some b)

theorem rel_delete (g : Matrix n) (x : Option (Fin n)) :
    rel (deleteVertex g x) = cut (rel g) (localFault x) := by
  funext a b
  apply propext
  cases x <;> simp [deleteVertex,cut,rel,localFault,live,ne_comm]

def restrict (g : Matrix n) (D : Edges n) : Matrix n := fun a b => g a b && D.contains (a,b)
theorem rel_restrict (g : Matrix n) (D : Edges n) :
    rel (restrict g D) = keep (rel g) D := by
  funext a b
  apply propext
  simp [rel,restrict,keep]

def options (n : Nat) := none :: (List.finRange n).map some

theorem options_complete {f : Fault n} (h : single true true f) :
    ∃ x, x ∈ options n ∧ localFault x = f := by
  cases f with
  | ok => exact ⟨none,List.mem_cons_self,rfl⟩
  | vertex x => exact ⟨some x,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩),rfl⟩
  | edge _ _ | pair _ _ => simp [single] at h

def test (g : Matrix n) (S T : Hit.V n) (D : Edges n) : Bool :=
  (options n).all fun x => S.all fun s => (List.range (n+1)).all fun k =>
    let before := frontier (deleteVertex g x) s k
    let after := frontier (deleteVertex (restrict g D) x) s k
    T.all fun t => !before.contains t || after.contains t

theorem test_iff (g : Matrix n) (S T : Hit.V n) (D : Edges n) :
    test g S T D = true ↔
      Preserves (rel g) (keep (rel g) D) (unit n) (productPairs S T) (single true true) := by
  simp only [test,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem,frontier_spec,rel_delete,rel_restrict]
  constructor
  · intro h
    apply preserves_of_route (fun _ _ e => e.1)
    rintro f hf s t ⟨hs,ht⟩ b ⟨_,p,le⟩
    obtain ⟨x,hx,rfl⟩ := options_complete hf
    obtain ⟨a,k⟩ := shortest (positive _) p
    obtain ⟨_,q,l⟩ := (h x hx s hs a (Nat.lt_succ_of_le (finite_length k)) t ht).resolve_left
      (fun bad => bad ⟨_,k.1,Nat.le_refl _⟩)
    exact ⟨_,q,Nat.le_trans l (Nat.le_trans (k.2 p) le)⟩
  · intro pr x _ s hs k _ t ht
    by_cases h : Within (cut (rel g) (localFault x)) (unit n) s t k
    · exact .inr ((pr.2 _ (by cases x <;> simp [localFault,single]) s t ⟨hs,ht⟩ k).mp h)
    · exact .inl h
end SubsetFT.Rect
