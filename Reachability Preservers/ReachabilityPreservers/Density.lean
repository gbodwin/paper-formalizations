import ReachabilityPreservers.Joint

namespace ReachabilityPreservers.Density
open Finset
def credit (a q : ℕ) := ∑ i ∈ range q, a/(i+1)

theorem cap (a L q : ℕ) (h : q ≤ 2^L) : credit a q ≤ (L+1)*a := by
  induction L generalizing q with
  | zero =>
    have : q = 0 ∨ q = 1 := by simp at h; omega
    rcases this with rfl|rfl <;> simp [credit]
  | succ L ih =>
    rw [pow_succ] at h
    by_cases t : q ≤ 2^L
    · exact (ih q t).trans (Nat.mul_le_mul_right _ (by omega))
    let b := 2^L
    have z : q-b ≤ b := by unfold b; omega
    have pos : 0 < b := by unfold b; positivity
    have half : (∑ i ∈ range (q-b), a/(b+i+1)) ≤ a := by
      calc
        _ ≤ ∑ _i ∈ range (q-b), a/b := sum_le_sum fun i _ =>
          Nat.div_le_div_left (by omega) pos
        _ = (q-b)*(a/b) := by simp
        _ ≤ b*(a/b) := Nat.mul_le_mul_right _ z
        _ ≤ _ := Nat.mul_div_le _ _
    have ex : credit a q = credit a b + ∑ i ∈ range (q-b), a/(b+i+1) := by
      unfold credit
      conv => lhs; rw [show q = b+(q-b) by unfold b; omega, sum_range_add]
    rw [ex,Nat.succ_mul]
    exact Nat.add_le_add (ih b le_rfl) half

theorem pay (a b q : ℕ) (h : q ≤ a) (l : 0 < q) (u : b ≤ q) :
    a*(q-b) ≤ 2*q*(credit a q-credit a b) := by
  have eq : credit a q = credit a b + ∑ i ∈ range (q-b), a/(b+i+1) := by
    unfold credit
    conv => lhs; rw [show q = b+(q-b) by omega, sum_range_add]
  rw [eq,Nat.add_sub_cancel_left,mul_sum,mul_comm a]
  calc
    _ = ∑ _i ∈ range (q-b), a := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      have ge : q ≤ a/q*q := by simpa using Nat.mul_le_mul_right q (Nat.one_le_div_iff l |>.2 h)
      have lt := Nat.lt_div_mul_add (a := a) l
      apply le_trans _ (Nat.mul_le_mul_left (2*q)
        (Nat.div_le_div_left (show b+i+1 ≤ q by omega) (by omega : 0 < b+i+1)))
      rw [mul_assoc, mul_comm q]
      omega

variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V}

def served (Q B : Graph V) := Q.filter fun p => p.2 ∈ Search.fromNode B p.1

def valid (G Q B : Graph V) := B ⊆ G ∧ 0 < (served Q B).card

instance (G Q B : Graph V) : Decidable (valid G Q B) := by unfold valid; infer_instance

def prefer (G Q A B : Graph V) :=
  if valid G Q A ∧ (¬ valid G Q B ∨ A.card*(served Q B).card ≤ B.card*(served Q A).card)
    then A else B

def best (G Q : Graph V) : List (Graph V) → Graph V
  | [] => G
  | B::L => prefer G Q B (best G Q L)

def good (G Q : Graph V) (w : ℕ) (B : Graph V) :=
  valid G Q B ∧ B.card*Q.card ≤ w*(served Q B).card

theorem transfer {A B : Graph V} {w : ℕ} (x : good G Q w A) (y : valid G Q B)
    (z : B.card*(served Q A).card ≤ A.card*(served Q B).card) : good G Q w B := by
  refine ⟨y,Nat.le_of_mul_le_mul_right ?_ x.1.2⟩
  calc
    _ = B.card*(served Q A).card*Q.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right Q.card z
    _ = A.card*Q.card*(served Q B).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ x.2
    _ = _ := by ring

theorem winner {w : ℕ} {L : List (Graph V)} (x : ∃ B ∈ L, good G Q w B) :
    good G Q w (best G Q L) := by
  induction L with
  | nil => simp at x
  | cons A L ih =>
    obtain ⟨B,h,b⟩ := x
    rw [best,prefer]
    rcases List.mem_cons.mp h with rfl|h
    · split
      · exact b
      next e =>
        push Not at e
        exact transfer b (e b.1).1 (e b.1).2.le
    · have t := ih ⟨B,h,b⟩
      split
      next e => exact transfer t e.1 (e.2.resolve_left (not_not.mpr t.1))
      exact t

def run (G : Graph V) (menu : Graph V → List (Graph V)) : ℕ → Graph V → Graph V
  | 0, _ => ∅
  | f+1, Q =>
    if Q = ∅ then ∅ else
    let B := best G Q (menu Q)
    B ∪ run G menu f (Q \ served Q B)

/-- Residuals actually inspected, in order, with no demand on unvisited states. -/
def trace (G : Graph V) (menu : Graph V → List (Graph V)) :
    ℕ → Graph V → List (Graph V)
  | 0, _ => []
  | f+1, Q => if Q = ∅ then [] else
    Q :: trace G menu f (Q \ served Q (best G Q (menu Q)))

theorem rounds {menu : Graph V → List (Graph V)} {w a : ℕ} (f : ℕ)
    (ok : ∀ R ∈ trace G menu f Q, ∃ B ∈ menu R, good G R w B)
    (fuel : Q.card ≤ f) (bound : Q.card ≤ a) :
    run G menu f Q ⊆ G ∧ (∀ p ∈ Q, Reach (run G menu f Q) p.1 p.2) ∧
    (run G menu f Q).card*a ≤ 2*w*credit a Q.card := by
  induction f generalizing Q with
  | zero =>
    have : Q = ∅ := card_eq_zero.mp (by omega)
    simp [this,run]
  | succ f ih =>
    by_cases empty : Q = ∅
    · simp [empty,run]
    let B := best G Q (menu Q)
    let R := Q \ served Q B
    simp only [trace,empty,↓reduceIte,List.mem_cons] at ok
    have t : good G Q w B := winner (ok Q (.inl rfl))
    have x := t.1.2
    have y : R.card = Q.card - (served Q B).card :=
      card_sdiff_of_subset (filter_subset _ _)
    have s := card_le_card (show served Q B ⊆ Q from filter_subset _ _)
    have u : R.card ≤ Q.card := by omega
    obtain ⟨m,l,b⟩ := ih (Q := R) (fun T m => ok T (.inr m)) (show R.card ≤ f by omega) (u.trans bound)
    have inc := pay a R.card Q.card bound (by omega) u
    rw [show Q.card-R.card = (served Q B).card by omega] at inc
    have charge : B.card*a ≤ 2*w*(credit a Q.card-credit a R.card) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Q.card)
      calc
        _ = B.card*Q.card*a := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ t.2
        _ = w*(a*(served Q B).card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ inc
        _ = _ := by ring
    simp only [run,empty,↓reduceIte]
    change B ∪ run G menu f R ⊆ G ∧ _ ∧ _
    refine ⟨union_subset t.1.1 m,?_,?_⟩
    · intro p hp
      by_cases v : p ∈ served Q B
      · exact liftReach subset_union_left ((Search.from_spec _ _ _).mp (mem_filter.mp v).2)
      exact liftReach subset_union_right (l p (mem_sdiff.mpr ⟨hp,v⟩))
    · have mono : credit a R.card ≤ credit a Q.card :=
        sum_le_sum_of_subset (range_mono u)
      apply le_trans (Nat.mul_le_mul_right a (card_union_le B (run G menu f R)))
      rw [add_mul]
      apply (Nat.add_le_add charge b).trans
      rw [← mul_add,Nat.sub_add_cancel mono]

def active (G P : Graph V) := (served P G).filter fun p => p.1 ≠ p.2

def solve (G P : Graph V) (menu : Graph V → List (Graph V)) :=
  run G menu P.card (active G P)

theorem solve_spec {P : Graph V} {menu : Graph V → List (Graph V)} {w L : ℕ}
    (ok : ∀ R ∈ trace G menu P.card (active G P), ∃ B ∈ menu R, good G R w B)
    (bound : P.card ≤ 2^L) :
    Preserves G (solve G P menu) P ∧ (solve G P menu).card ≤ 2*w*(L+1) := by
  have le : (active G P).card ≤ P.card :=
    card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  obtain ⟨sub,all,b⟩ := rounds P.card ok le (le.trans bound)
  refine ⟨⟨sub,fun p hp path => ?_⟩,Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^L)⟩
  · by_cases eq : p.1 = p.2
    · rw [eq]
    exact all p (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,(Search.from_spec _ _ _).mpr path⟩,eq⟩)
  · rw [mul_assoc (2*w)]
    exact b.trans (Nat.mul_le_mul_left _ (cap _ _ _ (le.trans bound)))
end ReachabilityPreservers.Density
