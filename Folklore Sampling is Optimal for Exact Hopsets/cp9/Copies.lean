import Attainment
namespace BH.Sample
open Finset
variable {V W : Type} {E : V → V → Prop} {F : W → W → Prop}

theorem concat {u v t m l} (p : Directed E u v m) (q : Directed E v t l) :
    Directed E u t (m+l) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih =>
    rw [Nat.succ_add]
    exact .cons e (ih q)

theorem mapPath (f : V → W) (edge : ∀ u v, E u v → F (f u) (f v))
    {u v m} (p : Directed E u v m) : Directed F (f u) (f v) m := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (edge _ _ e) ih

def Worst (n p D : ℕ) : Prop := ∀ (V : Type) [Fintype V], Fintype.card V ≤ n →
  ∀ E : V → V → Prop, ∃ H : Finset (V × V), H.card ≤ p ∧ Shortcut E H D

def Copies (k : ℕ) (E : V → V → Prop) (u v : Fin k × V) := u.1 = v.1 ∧ E u.2 v.2

theorem sameCopy {k : ℕ} {u v : Fin k × V} {m} (p : Directed (Copies k E) u v m) :
    u.1 = v.1 ∧ Directed E u.2 v.2 m := by
  induction p with
  | nil => exact ⟨rfl,.nil _⟩
  | cons e _ ih => exact ⟨e.1.trans ih.1,.cons e.2 ih.2⟩

theorem copy_bound {n p D k : ℕ} (worst : Worst n p D) (hk : 0 < k) :
    Worst (n/k) (p/k) D := by
  classical
  intro U inst card G
  have hcard : Fintype.card (Fin k × U) ≤ n := by
    rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
    exact (Nat.le_div_iff_mul_le hk).mp card
  obtain ⟨H,budget,short⟩ := worst _ hcard (Copies k G)
  let group := fun i : Fin k => H.filter fun e => e.1.1 = i
  have sum : ∑ i, (group i).card = H.card := by
    unfold group
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp
  obtain ⟨i,hi⟩ : ∃ i, (group i).card ≤ p/k := by
    by_contra! h
    have hsum := sum_le_sum (s:=univ) (fun i hi => show p/k+1 ≤ (group i).card from h i)
    rw [sum, sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at hsum
    have := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (p/k))
    exact (not_lt_of_ge (hsum.trans budget)) this
  let f := fun e : (Fin k × U) × (Fin k × U) => (e.1.2,e.2.2)
  let K := (group i).image f
  refine ⟨K,card_image_le.trans hi,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨m,pm⟩ := short.1 _ (mem_filter.mp hx).1
    exact ⟨m,(sameCopy pm).2⟩
  intro u v hv
  obtain ⟨m,pm⟩ := hv
  have pu : Directed (Copies k G) (i,u) (i,v) m :=
    mapPath (fun u => (i,u)) (fun _ _ e => ⟨rfl,e⟩) pm
  obtain ⟨l,hl,q⟩ := short.2 _ _ ⟨m,pu⟩
  have project {x y : Fin k × U} {r} (a : Directed (fun s t => Copies k G s t ∨ (s,t) ∈ H) x y r)
      (hx : x.1 = i) : Directed (fun s t => G s t ∨ (s,t) ∈ K) x.2 y.2 r := by
    induction a with
    | nil => exact .nil _
    | @cons s t z r e _ ih =>
      rcases e with e|e
      · exact .cons (.inl e.2) (ih (e.1.symm.trans hx))
      obtain ⟨m,pq⟩ := short.1 _ e
      have eq : s.1 = t.1 := (sameCopy pq).1
      exact .cons (.inr (mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨e,hx⟩,rfl⟩)) (ih (eq.symm.trans hx))
  exact ⟨l,hl,project q rfl⟩
end BH.Sample
#print axioms BH.Sample.copy_bound
