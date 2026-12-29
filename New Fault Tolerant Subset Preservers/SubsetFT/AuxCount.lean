import SubsetFT.Auxiliary
namespace SubsetFT.Select
open Review Std Scale
variable {n : Nat} {s : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p lastQ : Fin n → Fin n}
abbrev Index (n : Nat) := Fin n × Fin n × Hit.V n

/-- Each side component at x on a path ending in z charges (v,z).
A synthetic source arc that also belongs to G may be counted as well.
The connector choices are indexed by distinct (target, path label, route). -/
def Haux (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (X : Rel n) (q : Fin n → Fin n → Fin n → Fin n)
    (C : List (Index n)) (e f : Index n → Fin n × Fin n) : Rel n :=
  fun u v => (∃ x y z, X x z ∧ Next (Below G w s p) x y z ∧
    Below G w s p x v ∧ ¬Below G w s p y v ∧ v ≠ x ∧ q x z v = u ∧ G u v) ∨
    ∃ i, i ∈ C ∧ ((u,v) = e i ∨ (u,v) = f i)

theorem sumAux (pos : Positive G w) (X : Rel n) (D : Edges n)
    (bill : ∀ x z, X x z → ∀ v, Below G w s p x v → (v,z) ∈ D)
    (q : Fin n → Fin n → Fin n → Fin n) (C : List (Index n))
    (e f : Index n → Fin n × Fin n) :
    AtMost true (Haux G w s p X q C e f) (D.length + 2*C.length) := by
  classical
  have one : ∀ i : Fin n × Fin n, ∃ x, ∀ y, LCA (Below G w s p) y i.1 i.2 → x = y := by
    intro i
    by_cases h : ∃ x, LCA (Below G w s p) x i.1 i.2
    · obtain ⟨x,h⟩ := h
      exact ⟨x,fun _ k => lca_unique pos h k⟩
    exact ⟨s,fun y k => False.elim (h ⟨y,k⟩)⟩
  let E := D.map fun i => (q (Classical.choose (one i)) i.2 i.1,i.1)
  refine ⟨E ++ (C.map e ++ C.map f),?_,by simp [E];omega⟩
  intro u v h
  left
  rcases h with ⟨x,y,z,h,nx,a,b,_,rfl,_⟩|⟨i,hi,h⟩
  · have := Classical.choose_spec (one (v,z)) x (offLCA nx a b)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,bill x z h v a,by rw [this]⟩)
  apply List.mem_append_right
  rcases h with h|h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hi,h.symm⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,h.symm⟩)

theorem count19 (pos : Positive G w) (s : Fin n) (p : Fin n → Fin n)
    (r z : Fin n) (q : Fin n → Fin n → Fin n → Fin n) (C : List (Index n))
    (e f : Index n → Fin n × Fin n) :
    AtMost true (Haux G w s p (fun x j => Below G w s p r x ∧ j = z) q C e f)
      ((branch G w s p r).length + 2*C.length) := by
  have h := sumAux pos (s := s) (p := p) (fun x j => Below G w s p r x ∧ j = z)
    ((branch G w s p r).map (fun v => (v,z)))
    (by rintro x _ ⟨rx,rfl⟩ v xv; exact List.mem_map.mpr ⟨v,member_branch.mpr (rx.trans xv),rfl⟩) q C e f
  simpa using h

theorem count21 (pos : Positive G w) (un : Unique G w) (out : Out G (tree G p) w s)
    (hp : Intersections (Below G w s p) lastQ) (S : Hit.V n) (nd : S.Nodup)
    (q : Fin n → Fin n → Fin n → Fin n) (C : List (Index n)) (nc : C.Nodup)
    (ok : ∀ i, i ∈ C → Record G w s p S (fun x j => lastQ x = j) i.1 i.2.1 i.2.2 ∧
      i.2.2.length ≤ n/S.length) (e f : Index n → Fin n × Fin n) :
    AtMost true (Haux G w s p (fun x j => lastQ x = j) q C e f) (7*n*height n) := by
  obtain ⟨D,d,bill⟩ := incidence hp
  obtain ⟨E,cov,len⟩ := sumAux pos (fun x j => lastQ x = j) D
    (by rintro x _ rfl;exact bill x) q C e f
  obtain ⟨M,k,h⟩ := perSource pos un out hp S (n/S.length)
  have sub : C ⊆ M := by
    rintro ⟨t,z,l⟩ j
    obtain ⟨⟨a,x,k,eq,_,_,o,b,ne⟩,le⟩ := ok _ j
    change lastQ x = z at eq
    rw [← eq]
    exact h _ a x _ _ o b ne le
  have small := nc.length_le_of_subset sub
  have sl := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl
  have a := Nat.mul_div_le n S.length
  have b : S.length*(n/S.length+2) ≤ 3*n := by rw [Nat.mul_add];omega
  rw [Nat.mul_comm (height n),← Nat.mul_assoc] at k
  have h := Nat.mul_le_mul_right (height n) b
  rw [Nat.mul_assoc 3] at h
  refine ⟨E,cov,?_⟩
  rw [Nat.mul_assoc 7]
  omega
end SubsetFT.Select
