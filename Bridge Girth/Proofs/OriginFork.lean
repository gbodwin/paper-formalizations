import OriginFinite
set_option autoImplicit false
namespace Bridge.Clean.Origin.Fork
variable {t i j q r x y k : Nat}

def len (t : Nat) := t+5
def size (t : Nat) := 11+3*t
def point (t q i : Nat) :=
  if q=0 then
    if i≤t then 4+i else if i=t+1 then 2 else if i=t+2 then 3 else if i=t+3 then 0 else 1
  else if q=1 then
    if i≤t+2 then 5+t+i else if i=t+3 then 1 else 2
  else
    if i=0 then 8+2*t else if i=1 then 0 else if i=t+4 then 3 else 7+2*t+i

def row (t q : Nat) := (List.range (len t)).map (fun i => (q,point t q i))
def rows (t : Nat) := row t 0 ++ row t 1 ++ row t 2
def edge (t q x y : Nat) :=
  q < 3 ∧ ∃ i j, i<j ∧ j<len t ∧ point t q i=x ∧ point t q j=y

theorem inject (a : i<len t) (b : j<len t) (e : point t q i=point t q j) : i=j := by
  unfold len at *
  unfold point at e
  split at e
  · grind
  · grind

theorem inside (m : i<len t) : point t q i<size t := by
  unfold len at *
  unfold point size
  grind

theorem rowMem : inc (row t r) q x ↔ q=r ∧ ∃ i, i<len t ∧ point t q i=x := by
  simp [inc,row];grind

theorem incidence : inc (rows t) q x ↔ q<3 ∧ ∃ i, i<len t ∧ point t q i=x := by
  change (q,x)∈row t 0 ++ row t 1 ++ row t 2 ↔ _
  rw [List.mem_append,List.mem_append]
  change (inc (row t 0) q x ∨ inc (row t 1) q x) ∨ inc (row t 2) q x ↔ _
  rw [rowMem,rowMem,rowMem];grind

theorem disj (ne : q ≠ r) : ∀ a ∈ row t q, ∀ b ∈ row t r, a ≠ b := by
  rintro ⟨a,b⟩ m _ n rfl
  exact ne ((rowMem.mp m).1.symm.trans (rowMem.mp n).1)

theorem labelND : (row t q).Nodup := by
  apply mapDistinct List.nodup_range
  intro i m j n e
  exact inject (List.mem_range.mp m) (List.mem_range.mp n) (Prod.mk.inj e).2

theorem data (t : Nat) : Data (edge t) (rows t) (List.range 3) (List.range (size t)) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,List.nodup_range,List.nodup_range,?_,?_⟩
  · rintro q x ⟨_,i,j,a,b,c,d⟩
    exact Nat.ne_of_lt a (inject (by omega) b (c.trans d.symm))
  · rintro q x y z ⟨u,i,j,a,b,c,d⟩ ⟨_,k,l,e,f,g,h⟩
    have := inject b (show k<len t by omega) (d.trans g.symm)
    exact ⟨u,i,l,by omega,f,c,h⟩
  · rintro q x y ⟨u,i,j,a,b,c,d⟩
    exact ⟨incidence.mpr ⟨u,i,by omega,c⟩,incidence.mpr ⟨u,j,b,d⟩⟩
  · intro q x y a b ne
    obtain ⟨u,i,m,rfl⟩ := incidence.mp a
    obtain ⟨_,j,n,rfl⟩ := incidence.mp b
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact .inl ⟨u,i,j,h,n,rfl,rfl⟩
    · exact False.elim (ne (h ▸ rfl))
    · exact .inr ⟨u,j,i,h,m,rfl,rfl⟩
  · rw [rows,List.nodup_append,List.nodup_append]
    refine ⟨⟨labelND,labelND,disj (by decide)⟩,labelND,?_⟩
    intro a m b n
    rcases List.mem_append.mp m with u|u <;> exact disj (by decide) a u b n
  · rintro ⟨q,x⟩ a;exact List.mem_range.mpr (incidence.mp a).1
  rintro ⟨q,x⟩ a
  obtain ⟨_,i,m,rfl⟩ := incidence.mp a
  exact List.mem_range.mpr (inside m)

end Bridge.Clean.Origin.Fork
