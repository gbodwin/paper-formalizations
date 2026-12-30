import Compare
set_option autoImplicit false
namespace Bridge.Clean.Layers

abbrev V := Nat × Nat
abbrev P := V × V
def ground (w : Nat) := square (List.range w)
def labs (w : Nat) := square (ground w)
def jump (k : Nat) : P := ((0,0),(k,0))
def active (k : Nat) (p : P) := p.2.1 = p.1.1 + 1 ∨ p = jump k
def net (w k : Nat) : Edge P V := fun p x y =>
  p ∈ labs w ∧ active k p ∧ x = p.1 ∧ y = p.2
noncomputable def rows (w k : Nat) : Rows P V :=
  (labs w).map (fun p => (p,p.1)) ++ (select (labs w) (active k)).map (fun p => (p,p.2))

variable {w k : Nat} {p : P} {x : V}
theorem grow (hk : 0 < k) (a : active k p) : p.1.1 < p.2.1 := by
  rcases a with eq|eq
  · omega
  subst p; exact hk

theorem groundMem : x ∈ ground w ↔ x.1 < w ∧ x.2 < w := by
  obtain ⟨a,b⟩ := x
  simp [ground]

theorem labMem : p ∈ labs w ↔ p.1 ∈ ground w ∧ p.2 ∈ ground w := by
  obtain ⟨a,b⟩ := p
  exact inSquare

theorem rowMem : inc (rows w k) p x ↔ p ∈ labs w ∧
    (x = p.1 ∨ (active k p ∧ x = p.2)) := by
  simp only [inc,rows,List.mem_append,List.mem_map,Prod.mk.injEq,sel]
  constructor
  · rintro (⟨q,h,rfl,e⟩|⟨q,⟨h,a⟩,rfl,e⟩)
    · exact ⟨h,.inl e.symm⟩
    exact ⟨h,.inr ⟨a,e.symm⟩⟩
  rintro ⟨h,e|⟨a,e⟩⟩
  · exact .inl ⟨_,h,rfl,e.symm⟩
  exact .inr ⟨_,⟨h,a⟩,rfl,e.symm⟩

theorem valid (w : Nat) (hk : 0 < k) :
    Data (net w k) (rows w k) (labs w) (ground w) := by
  have nd : (labs w).Nodup := sqND (sqND List.nodup_range)
  have ne : ∀ p, active k p → p.1 ≠ p.2 := by
    intro p h e
    have := grow hk h
    rw [e] at this; omega
  refine ⟨⟨?_,?_,?_,?_⟩,?_,nd,sqND List.nodup_range,?_,?_⟩
  · rintro p x ⟨_,h,a,b⟩; exact ne p h (a.symm.trans b)
  · rintro p x y z ⟨_,h,_,a⟩ ⟨_,_,b,_⟩; exact False.elim (ne p h (b.symm.trans a))
  · rintro p x y ⟨l,h,rfl,rfl⟩
    exact ⟨rowMem.mpr ⟨l,.inl rfl⟩,rowMem.mpr ⟨l,.inr ⟨h,rfl⟩⟩⟩
  · intro p x y a b diff
    obtain ⟨l,a'⟩ := rowMem.mp a
    rcases a' with f|⟨h,f⟩ <;> rcases (rowMem.mp b).2 with g|⟨h',g⟩
    · exact False.elim (diff (f.trans g.symm))
    · exact .inl ⟨l,h',f,g⟩
    · exact .inr ⟨l,h,g,f⟩
    exact False.elim (diff (f.trans g.symm))
  · refine List.nodup_append.mpr ⟨mapDistinct nd (fun _ _ _ _ h => (Prod.mk.inj h).1),
      mapDistinct (sub.nodup nd) (fun _ _ _ _ h => (Prod.mk.inj h).1),?_⟩
    intro a ha b hb e
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact ne _ (sel.mp hq).2 h
  · rintro ⟨p,x⟩ h; exact (rowMem.mp h).1
  · rintro ⟨p,x⟩ h
    obtain ⟨l,a⟩ := rowMem.mp h
    rcases a with rfl|⟨_,rfl⟩
    · exact (labMem.mp l).1
    exact (labMem.mp l).2

theorem counts (w k : Nat) : (ground w).length = w*w ∧ (labs w).length = (w*w)*(w*w) ∧
    (w*w)*(w*w) ≤ (rows w k).length ∧ (rows w k).length ≤ 2*((w*w)*(w*w)) := by
  have g : (ground w).length = w*w := by simp [ground,sqLength]
  have l : (labs w).length = (w*w)*(w*w) := by rw [labs,sqLength,g]
  have a : (select (labs w) (active k)).length ≤ (labs w).length := sub.length_le
  refine ⟨g,l,?_⟩
  rw [rows,List.length_append,List.length_map,List.length_map]; omega

variable {r : P} {m : Nat} {v : Nat → V} {e : Nat → P}

theorem shape (hk : 2 ≤ k) (z : Witness (net w k) All r m v e) :
    r = jump k ∧ m = k ∧ ∀ i, i ≤ m → (v i).1 = i := by
  have rise : ∀ i, i < m → (v i).1 < (v (i+1)).1 := by
    intro i hi
    obtain ⟨_,a,f,g⟩ := z.step i hi
    rw [f,g]; exact grow (by omega) a
  have low : ∀ i, i ≤ m → (v 0).1+i ≤ (v i).1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro l; have := rise i l; have := ih (by omega); omega
  have last := low m (Nat.le_refl _)
  have pos := z.pos
  obtain ⟨_,a,f,g⟩ := z.river
  have chord : r = jump k := by
    rcases a with h|h
    · rw [← f,← g] at h
      have one : m = 1 := by omega
      subst m
      obtain ⟨_,_,u,t⟩ := z.step 0 (by decide)
      exact False.elim (z.diff 0 (by decide) (Prod.ext (u.symm.trans f) (t.symm.trans g)))
    exact h
  subst r
  have coord : ∀ i, i ≤ m → (v i).1 = i := by
    intro i
    induction i with
    | zero => intro _; rw [f]; rfl
    | succ i ih =>
      intro l
      obtain ⟨_,act,u,t⟩ := z.step i l
      have eq := act.resolve_right (z.diff i l)
      rw [← u,← t,ih (by omega)] at eq
      exact eq
  have endpt := coord m (Nat.le_refl _)
  rw [g] at endpt
  exact ⟨rfl,endpt.symm,coord⟩

theorem girth (w : Nat) (hk : 2 ≤ k) : Free (net w k) All k := by
  intro r m v e le z
  have := (shape hk z).2.1; omega

end Bridge.Clean.Layers
