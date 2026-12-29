import SubsetFT.Cyclic
namespace SubsetFT.Directed
open Rect
variable {n : Nat} {s t : Fin n} {g : Matrix n} {w : Cost n Nat} {a : Refined Nat}

/-- Reachable endpoint and cost records within a hop budget. -/
def traces (g : Matrix n) (w : Cost n Nat) (s : Fin n) : Nat → List (Fin n × Nat)
  | 0 => [(s,0)]
  | k+1 =>
    let L := traces g w s k
    L ++ L.flatMap fun i =>
      ((List.finRange n).filter (g i.1)).map fun j => (j,i.2+w i.1 j)

theorem sound {k b : Nat} (h : (t,b) ∈ traces g w s k) :
    Walk (rel g) w s t b := by
  induction k generalizing t b with
  | zero =>
    simp [traces] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .nil
  | succ k ih =>
    rw [traces] at h
    rcases List.mem_append.mp h with h|h
    · exact ih h
    obtain ⟨⟨u,c⟩,hu,he⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp he
    cases e
    exact .step (ih hu) (List.mem_filter.mp hj).2

theorem traceWalk (q : Walk (rel g) (refineCost w) s t a) :
    ∀ k, a.hops ≤ k → (t,a.cost) ∈ traces g w s k := by
  induction q with
  | nil =>
    intro k _
    induction k with
    | zero => exact List.mem_cons_self
    | succ k ih => rw [traces]; exact List.mem_append_left _ (ih (Nat.zero_le _))
  | @step u v d p e ih =>
    rintro (_|k) h
    · exact False.elim (Nat.not_succ_le_zero _ h)
    rw [traces]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(u,d.cost),ih k (Nat.le_of_succ_le_succ h),List.mem_map.mpr
        ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,e⟩,rfl⟩⟩)

theorem reaches {b : Nat} :
    Within (rel g) w s t b ↔ ∃ c, (t,c) ∈ traces g w s n ∧ c ≤ b := by
  constructor
  · rintro ⟨_,p,l⟩
    obtain ⟨_,q,rfl⟩ := p.lift
    have pos : Positive (rel g) (refineCost w) :=
      fun _ _ _ k => Nat.not_succ_le_zero 0 (k.2 (Nat.zero_le _))
    obtain ⟨a,h⟩ := shortest pos q
    refine ⟨_,traceWalk h.1 _ ?_,Nat.le_trans (h.2 q).1 l⟩
    rcases interior pos h with ⟨_,e⟩|⟨_,V,nd,len,ok⟩
    · subst a; exact Nat.zero_le _
    have le := (List.nodup_cons.mpr ⟨fun h => (ok s h).1 rfl,nd⟩).length_le_of_subset
      (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
    rw [List.length_cons,List.length_finRange,len] at le
    exact le
  · rintro ⟨_,h,l⟩
    exact ⟨_,sound h,l⟩

def models (n : Nat) : List (Fault n) :=
  .ok :: ((List.finRange n).map Fault.vertex ++
    (cross (List.finRange n) (List.finRange n)).map fun e => Fault.edge e.1 e.2)

theorem models_spec {f : Fault n} : f ∈ models n ↔ General true f := by
  cases f <;> simp [models,cross,single,General]

def active (g : Matrix n) (f : Fault n) : Matrix n :=
  fun i j => g i j && match f with
    | .ok => true
    | .vertex x => i != x && j != x
    | .edge x y => !(i == x && j == y)
    | .pair x y => !(i == x && j == y) && !(i == y && j == x)

theorem active_spec (g : Matrix n) (f : Fault n) : rel (active g f) = cut (rel g) f := by
  funext i j
  apply propext
  cases f <;> simp [active,rel,cut,live] <;> grind

def compareCost (g : Matrix n) (w : Cost n Nat) (s : Fin n) (S : Hit.V n)
    (D : Edges n) (f : Fault n) : Bool :=
  let L := traces (active g f) w s n
  let R := traces (active (restrict g D) f) w s n
  L.all fun i => !S.contains i.1 || R.any fun j => j.1 == i.1 && decide (j.2 ≤ i.2)

theorem compare_spec (g : Matrix n) (w : Cost n Nat) (s : Fin n) (S : Hit.V n)
    (D : Edges n) (f : Fault n) :
    compareCost g w s S D f = true ↔ ∀ t, t ∈ S → ∀ b,
      Within (cut (rel g) f) w s t b → Within (cut (keep (rel g) D) f) w s t b := by
  rw [← rel_restrict,← active_spec,← active_spec]
  simp only [compareCost,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,reaches]
  constructor
  · rintro h t ht _ ⟨c,hc,l⟩
    obtain ⟨⟨u,d⟩,m,e,k⟩ := (h (t,c) hc).resolve_left (fun no => no (List.contains_iff_mem.mpr ht))
    change u = t at e
    subst u
    exact ⟨_,m,Nat.le_trans k l⟩
  · rintro h ⟨t,c⟩ hc
    by_cases ht : t ∈ S
    · obtain ⟨d,m,k⟩ := h t ht c ⟨c,hc,Nat.le_refl _⟩
      exact .inr ⟨(t,d),m,rfl,k⟩
    · exact .inl (fun h => ht (List.contains_iff_mem.mp h))
end SubsetFT.Directed
