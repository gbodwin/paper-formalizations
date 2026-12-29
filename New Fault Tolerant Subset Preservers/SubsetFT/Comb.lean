import SubsetFT.Basic
namespace SubsetFT.Comb
variable {n : Nat} {d v : Bool} {s i t : Fin n}

/-- Reverse the paper's indexing so all arcs are increasing.
The first floor(n/2) vertices form the backbone, the rest are leaves. -/
def arc (a b : Fin n) : Prop :=
  a.val < n/2 ∧ ((b.val = a.val+1 ∧ b.val < n/2) ∨ n/2 ≤ b.val)
def graph (n : Nat) (directed : Bool) : Rel n :=
  fun a b => arc a b ∨ (directed = false ∧ arc b a)
def weight (a b : Fin n) : Nat :=
  if max a.val b.val < n/2 then 1 else 4*n - 2*min a.val b.val

theorem geometry (n : Nat) (d : Bool) :
    (d = true → Forward (graph n d)) ∧ (d = false → Symm (graph n d)) ∧
    (∀ a, ¬graph n d a a) ∧ (∀ a b : Fin n, weight a b = weight b a ∧
      0 < weight a b ∧ weight a b ≤ 4*n) := by
  constructor
  · rintro rfl a b h
    simp [graph, arc] at h
    omega
  constructor
  · rintro rfl a b h
    simp [graph] at *
    exact h.symm
  constructor
  · intro a
    simp [graph, arc]
  · intro a b
    unfold weight
    rw [Nat.max_comm a.val b.val, Nat.min_comm a.val b.val]
    split <;> omega

/-- Cut just after i. At the last backbone vertex use no failure. -/
def failure (d v : Bool) (i : Fin n) : Fault n :=
  if h : i.val+1 < n/2 then
    let j : Fin n := ⟨i.val+1,by omega⟩
    if v then .vertex j else if d then .edge i j else .pair i j
  else .ok

theorem permitted : single d v (failure d v i) := by
  unfold failure
  split <;> cases d <;> cases v <;> simp [single]

theorem clear {a b : Fin n} (ha : a.val ≤ i.val) (hb : b.val ≤ i.val ∨ n/2 ≤ b.val) :
    live (failure d v i) a b := by
  unfold failure
  split <;> cases d <;> cases v <;> simp [live, Fin.ext_iff] <;> omega

theorem blocked {a b : Fin n} (ha : a.val ≤ i.val) (hb : i.val < b.val)
    (hc : b.val < n/2) (e : graph n d a b) (l : live (failure d v i) a b) : False := by
  simp only [graph, arc] at e
  have h : i.val+1 < n/2 := by omega
  cases d <;> cases v <;> simp [failure,h,live, Fin.ext_iff] at l <;> omega

theorem backbone (hs : s.val = 0) (hi : i.val < n/2) (a : Fin n) (ha : a.val ≤ i.val) :
    Walk (cut (graph n d) (failure d v i)) weight s a a.val := by
  cases n
  · omega
  rename_i n
  induction a using Fin.induction with
  | zero =>
    have : s = 0 := Fin.ext hs
    subst s
    exact .nil
  | succ j ih =>
    have k : j.castSucc.val ≤ i.val := by simp at *; omega
    have h : weight j.castSucc j.succ = 1 := by
      simp [weight] at * <;> omega
    have p := Walk.step (ih k) (v := j.succ)
      ⟨Or.inl ⟨by omega, Or.inl ⟨rfl,by omega⟩⟩,clear k (Or.inl ha)⟩
    rw [h] at p
    exact p

theorem route (hs : s.val = 0) (hi : i.val < n/2) (ht : n/2 ≤ t.val) :
    Walk (cut (graph n d) (failure d v i)) weight s t (4*n - i.val) := by
  have p := Walk.step (backbone (d := d) (v := v) hs hi i (Nat.le_refl _)) (v := t)
    ⟨Or.inl ⟨hi,Or.inr ht⟩,clear (Nat.le_refl _) (Or.inr ht)⟩
  have h : i.val + weight i t = 4*n-i.val := by unfold weight; split <;> omega
  rw [h] at p
  exact p

/-- Every affordable walk either stays on the source side of the cut or
spends its entire budget on its first spoke. This also handles backtracking. -/
theorem rigid {H : Rel n} (sub : Sub H (graph n d)) (hs : s.val = 0)
    (hi : i.val < n/2) {a : Fin n} {c : Nat}
    (p : Walk (cut H (failure d v i)) weight s a c) (hc : c ≤ 4*n-i.val) :
    (a.val ≤ i.val ∧ a.val ≤ c) ∨ (n/2 ≤ a.val ∧ c = 4*n-i.val ∧ H i a) := by
  induction p with
  | nil => exact Or.inl (by omega)
  | @step a b c _ e ih =>
    have pos := ((geometry n d).2.2.2 a b).2.1
    obtain ⟨ha,hh⟩ | h := ih (by omega)
    · have edge := sub e.1
      by_cases hb : b.val < n/2
      · have hle : b.val ≤ i.val := by
          apply Nat.le_of_not_gt; intro h
          exact blocked ha h hb edge e.2
        simp only [graph,arc] at edge
        exact Or.inl ⟨hle,by omega⟩
      · have eq : weight a b = 4*n-2*a.val := by unfold weight; split <;> omega
        have ai : a = i := Fin.ext (by omega)
        subst a
        exact Or.inr ⟨by omega,by omega,e.1⟩
    · omega

theorem forced {H P : Rel n} (hs : s.val = 0) (hi : i.val < n/2) (ht : n/2 ≤ t.val)
    (h : Preserves (graph n d) H weight P (single d v)) (hp : P s t) : H i t := by
  obtain ⟨c,p,hc⟩ := (h.2 _ (permitted (i := i)) s t hp (4*n-i.val)).mp
    ⟨_,route hs hi ht,Nat.le_refl _⟩
  rcases rigid h.1 hs hi p hc with k|k
  · omega
  · exact k.2.2
end SubsetFT.Comb
