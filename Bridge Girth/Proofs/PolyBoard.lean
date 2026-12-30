import PolyOrder
set_option autoImplicit false
namespace Bridge.Clean.Quadratic
open Sampling
open scoped Classical
variable {q : Nat} [NeZero q]

variable {f g : Poly q} {x y : Fin q} {r : Label q}

def vertices (q : Nat) : List (Poly q) :=
  table (List.finRange q) (fun _ => table (List.finRange q) (fun _ => List.finRange q))
def labels (q : Nat) : List (Label q) :=
  table (List.finRange q) (fun _ => table (List.finRange q) (fun _ => List.range 3))
def entries (q : Nat) : Rows (Label q) (Poly q) :=
  (table (List.finRange q) (fun _ => vertices q)).map (fun z => (place z.1 z.2,z.2))

omit [NeZero q] in
theorem covers (f : Poly q) : f∈vertices q :=
  member.mpr ⟨List.mem_finRange _,member.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩

omit [NeZero q] in
theorem cell : inc (entries q) r f ↔ place r.1 f=r := by
  constructor
  · intro m
    obtain ⟨⟨i,x⟩,_,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  intro h
  exact List.mem_map.mpr ⟨(r.1,f),member.mpr ⟨List.mem_finRange _,covers f⟩,Prod.ext h rfl⟩

theorem system : System (precedes q) (inc (entries q)) := by
  constructor
  · exact fun {_ _} h => Nat.lt_irrefl _ h.2.2
  · exact fun {_ _ _ _} h j => ⟨h.1,j.2.1,Nat.lt_trans h.2.2 j.2.2⟩
  · exact fun {_ _ _} h => ⟨cell.mpr h.1,cell.mpr h.2.1⟩
  intro r f g a b ne
  have i := cell.mp a
  have j := cell.mp b
  rcases Nat.lt_trichotomy (rank r.1 f) (rank r.1 g) with h|h|h
  · exact .inl ⟨i,j,h⟩
  · have z := (Prod.mk.inj (Prod.mk.inj (i.trans j.symm)).2).1
    have de : slope f r.1=slope g r.1 := by
      apply Fin.ext
      unfold rank at h
      rcases Nat.lt_trichotomy (slope f r.1).val (slope g r.1).val with s|s|s
      · have := Nat.mul_le_mul_right q s;rw [Nat.succ_mul] at this;omega
      · exact s
      have := Nat.mul_le_mul_right q s;rw [Nat.succ_mul] at this;omega
    unfold rank at h
    rw [de] at h
    exact False.elim (ne (tie z de (Fin.ext (Nat.add_left_cancel h))))
  exact .inr ⟨j,i,h⟩

theorem data : Data (precedes q) (entries q) (labels q) (vertices q) := by
  have nd : (vertices q).Nodup := tableND (List.nodup_finRange _)
    (fun _ _ => tableND (List.nodup_finRange _) (fun _ _ => List.nodup_finRange _))
  refine ⟨system,mapDistinct (tableND (List.nodup_finRange _) (fun _ _ => nd)) ?_,
    tableND (List.nodup_finRange _) (fun _ _ => tableND (List.nodup_finRange _)
    (fun _ _ => List.nodup_range)),nd,?_,fun _ _ => covers _⟩
  · exact fun _ _ _ _ e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2
  intro z i
  obtain ⟨⟨x,f⟩,_,rfl⟩ := List.mem_map.mp i
  exact member.mpr ⟨List.mem_finRange _,member.mpr ⟨List.mem_finRange _,
    List.mem_range.mpr (partLt _ _)⟩⟩

omit [NeZero q] in
theorem lengths (q : Nat) :
    (vertices q).length=q^3 ∧ (labels q).length=3*q^2 ∧ (entries q).length=q^4 := by
  simp only [vertices,labels,entries,List.length_map,Sampling.size,Dye.const,
    List.length_finRange,List.length_range,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  constructor;ac_rfl
  constructor <;> ac_rfl
end Bridge.Clean.Quadratic
