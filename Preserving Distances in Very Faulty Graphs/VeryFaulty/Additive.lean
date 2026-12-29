import VeryFaulty.Sourcewise
namespace VeryFaulty.Source
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {R : Rel V} {G H F : Edges V}
    {s t x y : V} {d r f : ℕ} {S : Finset V}

noncomputable def neighbors (R : Rel V) (x : V) : Finset V := by
  classical
  exact univ.filter fun y => R x y

omit [DecidableEq V] in
theorem neighbor : y ∈ neighbors R x ↔ R x y := by simp [neighbors]

theorem survivor_count (hx : ok F x) (hc : F.card ≤ f)
    (hr : r + 2*f ≤ (neighbors R x).card) :
    r ≤ (neighbors (alive R true F) x).card := by
  have sub : neighbors R x ⊆ neighbors (alive R true F) x ∪ (F.image Prod.fst ∪ F.image Prod.snd) := by
    intro y hy
    apply mem_union.mpr
    by_cases h : y ∈ F.image Prod.fst ∪ F.image Prod.snd
    · exact .inr h
    left
    apply neighbor.mpr
    refine ⟨neighbor.mp hy,?_⟩
    rintro ⟨a,b⟩ he hh
    have h₁ : a ≠ y := fun eq => h (mem_union_left _ (mem_image.mpr ⟨_,he,eq⟩))
    have h₂ : b ≠ y := fun eq => h (mem_union_right _ (mem_image.mpr ⟨_,he,eq⟩))
    unfold ok at hx
    simp only [hit] at hh
    grind
  have h : (neighbors R x).card ≤ (neighbors (alive R true F) x).card + (F.card + F.card) :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  omega

omit [Fintype V] [DecidableEq V] in
theorem alive_sym (valid : Valid true R) (h : alive R true F x y) : alive R true F y x := by
  refine ⟨valid rfl h.1,?_⟩
  intro e he hh
  have := h.2 e he
  simp only [hit] at hh this
  tauto

omit [Fintype V] [DecidableEq V] in
theorem arcs_sym : Valid true (arcs true H) := by
  intro _ x y h
  rcases h with h|⟨_,h⟩
  · exact .inr ⟨rfl,h⟩
  · exact .inl h

omit [Fintype V] [DecidableEq V] in
theorem from_source (sw : Sourcewise R true S f H) (hc : F.card ≤ f) (hs : s ∈ S)
    (p : Path (alive R true F) s t d) :
    ∃ b ≤ d, Path (alive (arcs true H) true F) s t b := by
  obtain ⟨b,hb,q⟩ := shortest p
  exact ⟨b,hb,sw.2 hs F hc q⟩

def Additive (R : Rel V) (H : Edges V) (f β : ℕ) : Prop :=
  (∀ ⦃x y⦄, arcs true H x y → R x y) ∧
  ∀ F : Edges V, F.card ≤ f → ∀ ⦃s t d⦄, Path (alive R true F) s t d →
    ∃ b ≤ d+β, Path (alive (arcs true H) true F) s t b

theorem augment (valid : Valid true R) (sw : Sourcewise R true S f H)
    (hits : ∀ x (F : Edges V), F.card ≤ f → r ≤ (neighbors (alive R true F) x).card →
      ∃ y ∈ S, y ∈ neighbors (alive R true F) x) :
    ∃ G, Additive R G f 2 ∧ G.card ≤ H.card + Fintype.card V*(r+2*f) := by
  classical
  let col := fun x => if (neighbors R x).card < r+2*f then
      (neighbors R x).image (fun y => (x,y)) else ∅
  let B := univ.biUnion col
  have hc : B.card ≤ Fintype.card V*(r+2*f) := by
    rw [← card_univ]
    apply card_biUnion_le_card_mul
    intro x _
    unfold col; split
    · exact card_image_le.trans (by omega)
    · simp
  have hb {x y} (h : (x,y) ∈ B) : R x y := by
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
    unfold col at hz
    split at hz
    · obtain ⟨w,hw,he⟩ := mem_image.mp hz
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact neighbor.mp hw
    · contradiction
  have incl {F : Edges V} : ∀ ⦃x y⦄, alive (arcs true H) true F x y →
      alive (arcs true (H ∪ B)) true F x y := by
    rintro x y ⟨h,hh⟩
    exact ⟨h.imp (mem_union_left _) (fun ⟨e,h⟩ => ⟨e,mem_union_left _ h⟩),hh⟩
  refine ⟨H ∪ B,⟨?_,?_⟩,(card_union_le _ _).trans (Nat.add_le_add_left hc _)⟩
  · rintro x y (h|⟨_,h⟩)
    · exact (mem_union.mp h).elim (fun h => sw.1 (.inl h)) hb
    · exact valid rfl ((mem_union.mp h).elim (fun h => sw.1 (.inl h)) hb)
  intro F hf s t d p
  induction p with
  | nil => exact ⟨0,by omega,.nil _⟩
  | @step x y t d he p ih =>
    by_cases h : (neighbors R x).card < r+2*f
    · obtain ⟨b,hb,p'⟩ := ih
      have edge : (x,y) ∈ B := by
        apply mem_biUnion.mpr
        refine ⟨x,mem_univ _,?_⟩
        rw [show col x = _ from ite_eq_left h]
        exact mem_image.mpr ⟨y,neighbor.mpr he.1,rfl⟩
      exact ⟨_,by omega,Path.step ⟨.inl (mem_union_right _ edge),he.2⟩ p'⟩
    have hx : ok F x := fun h => he.2 _ h (.inl ⟨rfl,.inl rfl⟩)
    obtain ⟨z,hz,hn⟩ := hits x F hf (survivor_count hx hf (by omega))
    have ez := alive_sym valid (neighbor.mp hn)
    obtain ⟨a,ha,q⟩ := from_source sw hf hz (.step ez (.nil _))
    obtain ⟨b,hb,r⟩ := from_source sw hf hz (.step ez (.step he p))
    exact ⟨a+b,by omega,((q.rev (fun _ _ h => alive_sym arcs_sym h)).join r).mono incl⟩

theorem theorem28 (R : Rel V) (valid : Valid true R) (f : ℕ) :
    ∃ G, Additive R G f 2 ∧ G.card^(2^f+1) ≤
      (36*Fintype.card V*logBudget (Fintype.card V) f)^(2^f+1) * Fintype.card V^(2^f) := by
  by_cases h : Fintype.card V = 0
  · have emp := Fintype.card_eq_zero_iff.mp h
    exact ⟨∅,⟨fun x => (emp.false x).elim,fun _ _ x => (emp.false x).elim⟩,by simp⟩
  let n := Fintype.card V
  let q := 2^f
  let k := logBudget n f
  have hn : 0 < n := Nat.pos_of_ne_zero h
  have hk : 2*f+1 ≤ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨L,hl,hL,hu⟩ := scale_parameter (by decide : 0 < 1) hn (Nat.succ_pos q)
  rw [one_mul,pow_succ] at hL
  rw [one_mul] at hu
  let r := L^q
  have hr : 0 < r := Nat.pow_pos hl
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right _ hl).trans hL
  obtain ⟨S,hS,hit⟩ := hitting
    (fun z => neighbors (alive R true (readFaults z)) z.1) r k hr (scenarios V f) hn
  have hits : ∀ x (F : Edges V), F.card ≤ f → r ≤ (neighbors (alive R true F) x).card →
      ∃ y ∈ S, y ∈ neighbors (alive R true F) x := by
    intro x F hc hr'
    obtain ⟨z,rfl,rfl⟩ := encode x F hc
    exact hit z hr'
  have hs : S.card*r ≤ 8*n*k := by
    calc
      _ ≤ (n/r+1)*k*r := Nat.mul_le_mul_right _ hS
      _ = (n/r*r+r)*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := Nat.div_mul_le_self n r; omega)
  obtain ⟨H,sw,hH⟩ := scaled R true S f valid hl hrn hs le_rfl
  obtain ⟨G,ag,hG⟩ := augment valid sw hits
  have hLn : L ≤ n := (Nat.le_mul_of_pos_left _ hr).trans hL
  have low : (r+2*f)*L ≤ k*n := by
    rw [Nat.add_mul]
    calc
      _ ≤ n+2*f*n := Nat.add_le_add hL (Nat.mul_le_mul_left _ hLn)
      _ = (2*f+1)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have bound : G.card*L ≤ 18*n^2*k := by
    calc
      _ ≤ (H.card+n*(r+2*f))*L := Nat.mul_le_mul_right _ hG
      _ = H.card*L+n*((r+2*f)*L) := by ring
      _ ≤ 16*n^2*k+n*(k*n) := Nat.add_le_add hH (Nat.mul_le_mul_left _ low)
      _ = 17*n^2*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  refine ⟨G,ag,(Nat.mul_le_mul_right_iff hn).mp ?_⟩
  change G.card^(q+1)*n ≤ (36*n*k)^(q+1)*n^q*n
  calc
    _ ≤ G.card^(q+1)*(2*L)^(q+1) := Nat.mul_le_mul_left _ hu
    _ = (2*(G.card*L))^(q+1) := by rw [← mul_pow]; ring
    _ ≤ (36*n*k*n)^(q+1) := Nat.pow_le_pow_left
      ((Nat.mul_le_mul_left _ bound).trans (by apply le_of_eq; ring)) _
    _ = _ := by rw [mul_pow, Nat.mul_assoc _ (n^q),← pow_succ]

end VeryFaulty.Source
