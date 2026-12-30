set_option autoImplicit false
namespace Bridge.Clean
variable {X Y Z : Type}

noncomputable def select (s : List X) (P : X → Prop) :=
  s.filter (fun x => @decide (P x) (Classical.propDecidable _))
noncomputable def count (s : List X) (P : X → Prop) := (select s P).length
noncomputable def mass (s : List X) (f : X → Y) (y : Y) :=
  count s (fun x => f x = y)

variable {s t : List X} {P Q : X → Prop} {f : X → Y}

@[simp] theorem sel {x : X} : x ∈ select s P ↔ x ∈ s ∧ P x := by
  simp [select]

theorem sub : (select s P).Sublist s := List.filter_sublist
theorem part (s : List X) (P : X → Prop) :
    count s P + count s (fun x => ¬ P x) = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : P a <;> simp [count,select,h] at ih ⊢ <;> omega

theorem mono (st : t.Sublist s) : count t P ≤ count s P :=
  (st.filter _).length_le

theorem weaker (h : ∀ x ∈ s, P x → Q x) : count s P ≤ count s Q := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    have := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    by_cases p : P a
    · simp [count,select,p,ha p] at *; omega
    · by_cases q : Q a <;> simp [count,select,p,q] at * <;> omega

theorem strict (h : ∀ x ∈ s, P x → Q x) {a : X} (ha : a ∈ s)
    (no : ¬ P a) (yes : Q a) : count s P < count s Q := by
  have lt : (select (select s Q) P).length < (select s Q).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a,sel.mpr ⟨ha,yes⟩,by simpa⟩
  have eq : select (select s Q) P = select s P := by
    unfold select
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases a : P x
    · simp [a,h x hx a]
    · simp [a]
  rw [eq] at lt
  exact lt

theorem mapDistinct (nd : s.Nodup)
    (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : (s.map f).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih hs (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    exact ha ((inj x (by simp [hx]) a (by simp) eq) ▸ hx)

theorem cardMap (nd : s.Nodup) (t : List Y)
    (fits : ∀ x ∈ s, f x ∈ t)
    (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : s.length ≤ t.length := by
  have sub' : s.map f ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact fits x hx
  simpa using (mapDistinct nd inj).length_le_of_subset sub'

theorem distinctCover (s : List X) : ∃ t : List X, t.Nodup ∧ t.length ≤ s.length ∧ s ⊆ t := by
  induction s with
  | nil => exact ⟨[],List.nodup_nil,Nat.le_refl _,fun _ h => h⟩
  | cons a s ih =>
    obtain ⟨t,nd,le,sub'⟩ := ih
    by_cases h : a ∈ t
    · exact ⟨t,nd,by simp; omega, List.cons_subset.mpr ⟨h,sub'⟩⟩
    · exact ⟨a::t,List.nodup_cons.mpr ⟨h,nd⟩,by simpa using le,List.cons_subset_cons a sub'⟩

theorem massMap {g : Y → Z} (y : Z) :
    mass (s.map f) g y = mass s (fun x => g (f x)) y := by
  simp [mass,count,select,List.filter_map,Function.comp_def]

theorem massOther (s : List X) (f : X → Y) {a b : Y} (ne : b ≠ a) :
    mass (select s (fun x => f x ≠ a)) f b = mass s f b := by
  unfold mass count select
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases eq : f x = b
  · simp [eq,ne]
  · simp [eq]

theorem capacity (s : List X) (f : X → Y) (labels : List Y) (C : Nat)
    (cover : ∀ x ∈ s, f x ∈ labels)
    (bound : ∀ y ∈ labels, mass s f y ≤ C) : s.length ≤ labels.length * C := by
  induction labels generalizing s with
  | nil =>
    cases s with
    | nil => simp
    | cons x s => exact False.elim (List.not_mem_nil (cover x (by simp)))
  | cons a labels ih =>
    let t := select s (fun x => f x ≠ a)
    have le : t.length ≤ labels.length * C := by
      apply ih
      · intro x hx
        obtain ⟨hx',ne⟩ := sel.mp hx
        exact (List.mem_cons.mp (cover x hx')).resolve_left ne
      · intro y hy
        exact Nat.le_trans (mono sub) (bound y (by simp [hy]))
    have eq : mass s f a + t.length = s.length := part s (fun x => f x = a)
    have := bound a (by simp)
    rw [List.length_cons,Nat.succ_mul]
    omega
end Bridge.Clean
