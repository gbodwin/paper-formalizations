import Weighted
set_option autoImplicit false
namespace Bridge.Clean
variable {X : Type} {l t : List X} {windows : List (List X)} {k C n : Nat}

noncomputable def tests (k : Nat) (windows : List (List X)) : List (X → Prop) :=
  windows.flatMap (fun b =>
    (select (sublists b) (fun u => k+1 ≤ u.length)).map (fun u x => x ∈ u))

theorem testsLarge (nd : l.Nodup) (inside : ∀ b ∈ windows, b.Sublist l)
    (R : X → Prop) (mem : R ∈ tests k windows) : k+1 ≤ count l R := by
  obtain ⟨b,hb,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  obtain ⟨p,a⟩ := sel.mp hu
  have ul := (enumOnly p).trans (inside b hb)
  apply Nat.le_trans a
  apply (ul.nodup nd).length_le_of_subset
  intro x hx
  exact sel.mpr ⟨ul.subset hx,hx⟩

theorem enumLen (b : List X) : (sublists b).length = 2^b.length := by
  induction b with
  | nil => simp [sublists]
  | cons x b ih => simp [sublists,ih,Nat.pow_succ,Nat.mul_two]

theorem testsFew (k : Nat) (thin : ∀ b ∈ windows, b.length ≤ C*k) :
    (tests k windows).length ≤ windows.length * 2^(C*k) := by
  induction windows with
  | nil => simp [tests]
  | cons b windows ih =>
    have h := ih (fun a ha => thin _ (List.mem_cons_of_mem _ ha))
    have a := Nat.pow_le_pow_right (n := 2) (by decide) (thin b (by simp))
    rw [← enumLen] at a
    simp only [tests,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add h (Nat.le_trans sub.length_le a)

theorem winPrice (hk : 1 ≤ k) (log : n ≤ 2^k) (num : windows.length ≤ n*n)
    (thin : ∀ b ∈ windows, b.length ≤ C*k) :
    2*2^(C+3)*(tests k windows).length ≤ (2^(C+3))^(k+1) := by
  have bound := Nat.le_trans (testsFew k thin)
    (Nat.mul_le_mul_right _ (Nat.le_trans num (Nat.mul_le_mul log log)))
  rw [@Nat.pow_succ' (2^(C+3)) k,Nat.mul_comm 2 (2^(C+3)),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_succ',← Nat.pow_mul,Nat.add_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem avoidTests (clear : ∀ R ∈ tests k windows, ¬ survives l R t)
    (b : List X) (hb : b ∈ windows) : count b (· ∈ t) < k+1 := by
  apply Nat.lt_of_not_ge
  intro h
  let u := select b (· ∈ t)
  have m : (fun x => x ∈ u) ∈ tests k windows :=
    List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨u,sel.mpr ⟨enumAll sub,h⟩,rfl⟩⟩
  exact clear _ m (fun _ _ hx => (sel.mp hx).2)

end Bridge.Clean
