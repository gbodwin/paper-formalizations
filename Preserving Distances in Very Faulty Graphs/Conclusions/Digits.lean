import Conclusions.Orient

namespace VeryFaulty.Digits
open Crossing Finset
variable {n k d : ℕ}

abbrev Table (k d : ℕ) := Fin k → Fin k → Fin d

/-- Multiply ordinary crossing prices by d, then add a base-d digit.
All spine weights stay zero. -/
def label (D : Table k d) : Cost (Fin n) := fun (x,y) =>
  d*cost k (x,y) + if ax : x.val < k then
    if ay : k ≤ y.val ∧ y.val-k < k then
      (D ⟨x.val,ax⟩ ⟨y.val-k,ay.2⟩).val else 0 else 0

theorem bound (D : Table k d) (hd : 0 < d) (z : Fin n × Fin n) :
    d*cost k z ≤ label D z ∧ label D z < d*(6*k+1) := by
  have hh := Nat.mul_le_mul_left d (show cost k z ≤ 6*k by
    simp only [cost]; split <;> omega)
  rw [Nat.mul_add d,Nat.mul_one]
  obtain ⟨x,y⟩ := z
  simp only [label]
  split_ifs <;> omega

theorem pay (h : 2*k ≤ n) (D : Table k d) (i j : Fin k) :
    label D (L h i,R h j) = d*price i j + (D i j).val := by
  simp [label,cost,L,R,price]

theorem cheap {E : Edges (Fin n)} {s t : Fin n} (D : Table k d)
    {a : ℕ} (p : Walk E (label D) s t a) (hd : 0 < d)
    (z : Fin n × Fin n) (lt : a < label D z) :
    ∃ b, Walk (E.erase z) (cost k) s t b ∧ d*b ≤ a := by
  induction p with
  | nil => exact ⟨0,.nil,by simp⟩
  | @forward x y a _ he ih =>
    obtain ⟨b,q,hb⟩ := ih (by omega)
    have ne : (x,y) ≠ z := by rintro rfl; omega
    exact ⟨_,q.forward (mem_erase.mpr ⟨ne,he⟩),by
      rw [Nat.mul_add]; exact Nat.add_le_add hb (bound D hd _).1⟩
  | @backward x y a _ he ih =>
    obtain ⟨b,q,hb⟩ := ih (by omega)
    have ne : (x,y) ≠ z := by rintro rfl; omega
    exact ⟨_,q.backward (mem_erase.mpr ⟨ne,he⟩),by
      rw [Nat.mul_add]; exact Nat.add_le_add hb (bound D hd _).1⟩

def view (dir : Bool) (k : ℕ) (G : Edges (Fin n)) :=
  if dir then orient k G else G

/-- Directed thresholds are measured by the real component of Weighted.Route.
For both modes fault arguments of the decoder use the actual input edge names. -/
def query (dir : Bool) (k : ℕ) (G : Edges (Fin n)) (w : Cost (Fin n)) (s t : Fin n)
    (F : Edges (Fin n)) (b : ℕ) :=
  if dir then DNear (orient k G \ F) w k s t b else Within (G \ F) w s t b

theorem read (dir two : Bool) (h : 2*k ≤ n) (hk : 0 < k) (D : Table k d)
    (i j : Fin k) (b : ℕ) :
    query dir k (graph h two (fun _ => true)) (label D) (L h (zero hk))
      (target h hk two j) (view dir k (faults n two i j)) b ↔
      d*price i j + (D i j).val ≤ b := by
  let B : Bits k := fun _ => true
  let z := (L h i,R h j)
  have eq : label D z = d*price i j + (D i j).val := pay h D i j
  have hd : 0 < d := Nat.zero_lt_of_lt (D i j).isLt
  constructor
  · intro answer
    have base : Within (graph h two B \ faults n two i j) (label D)
        (L h (zero hk)) (target h hk two j) b := by
      cases dir
      · exact answer
      · simpa only [roundtrip] using unorient
          (show DNear (orient k (graph h two B) \ orient k (faults n two i j))
            (label D) k _ _ b from answer)
    obtain ⟨a,p,ha⟩ := base
    by_contra! small
    obtain ⟨m,r,hm⟩ := cheap D p hd z (by omega)
    have cap : m ≤ price i j := by
      apply Nat.le_of_lt_succ
      apply (Nat.mul_lt_mul_left hd).mp
      rw [Nat.mul_succ]
      omega
    have q := separates h hk two B i j ((graph h two B).erase z)
      (erase_subset _ _) ⟨_,r.mono (by
        intro e he
        simp only [mem_erase,mem_sdiff] at he ⊢
        exact ⟨⟨he.1,he.2.1⟩,he.2.2⟩),cap⟩
    exact notMem_erase _ _ q
  intro ok
  have l : ∀ u v, label D (L h u,L h v) = 0 := by
    intro u v
    simp [label,cost,L,not_le.mpr v.isLt]
  have r : ∀ u v, label D (R h u,R h v) = 0 := by simp [label,cost,R]
  have path := reach h hk two B (label D) l r i j rfl
  rw [pay h] at path
  obtain ⟨a,p,ha⟩ := path
  have near : DNear (orient k (graph h two B) \ orient k (faults n two i j))
      (label D) k (L h (zero hk)) (target h hk two j) b :=
    ⟨a,p,ha.trans (Nat.cast_le.mpr ok)⟩
  cases dir
  · simpa [query,view,roundtrip,B] using unorient near
  · exact near

def Sound {State : Type} (dir two : Bool) (h : 2*k ≤ n) (hk : 0 < k) (f : ℕ)
    (enc : Cost (Fin n) → State) (dec : State → Edges (Fin n) → Set ℕ) (D : Table k d) :=
  let G := graph h two (fun _ => true)
  ∀ F, F ⊆ view dir k G → F.card ≤ f → ∀ b,
    b ∈ dec (enc (label D)) F ↔
      query dir k G (label D) (L h (zero hk)) (R h (zero hk)) F b

theorem distinguish {State : Type} {dir two : Bool} {h : 2*k ≤ n} {hk : 0 < k}
    {f : ℕ} (hf : (if two then 2 else 1) ≤ f)
    {enc : Cost (Fin n) → State} {dec : State → Edges (Fin n) → Set ℕ}
    {D T : Table k d} (u : Sound dir two h hk f enc dec D)
    (v : Sound dir two h hk f enc dec T) (eq : enc (label D) = enc (label T))
    (i j : Fin k) (hj : two = true ∨ j = zero hk) : D i j = T i j := by
  let F := view dir k (faults n two i j)
  have sub : F ⊆ view dir k (graph h two (fun _ => true)) := by
    unfold F
    cases dir
    · exact fault_sub h two (fun _ => true) i j
    · exact olift _ (fault_sub h two (fun _ => true) i j)
  have cap : F.card ≤ f := by
    have c := (fault_card n two i j).trans hf
    cases dir <;> simpa [F,view,osize] using c
  have t : target h hk two j = R h (zero hk) := by
    rcases hj with h'|rfl
    · simp [target,h']
    · simp [target]
  have compare (b : ℕ) :
      d*price i j + (D i j).val ≤ b ↔ d*price i j + (T i j).val ≤ b := by
    rw [← read dir two h hk D,← read dir two h hk T,t]
    exact (u F sub cap b).symm.trans (by rw [eq]; exact v F sub cap b)
  have a := (compare _).mp le_rfl
  have b := (compare _).mpr le_rfl
  exact Fin.ext (by omega)

/-- For either graph model, all k² digits are independently readable
with at most two failed edges. The encoder sees the varying weights. -/
theorem square_states (dir : Bool) (h : 2*k ≤ n) (hk : 0 < k) (d f : ℕ)
    (hf : 2 ≤ f) {State : Type} [Fintype State]
    (enc : Cost (Fin n) → State) (dec : State → Edges (Fin n) → Set ℕ)
    (ok : ∀ D : Table k d, Sound dir true h hk f enc dec D) :
    d^(k*k) ≤ Fintype.card State := by
  have inj : Function.Injective (fun D : Table k d => enc (label D)) := by
    intro D T eq
    funext i j
    exact distinguish hf (ok D) (ok T) eq i j (.inl rfl)
  simpa [Table,Fintype.card_fun,pow_mul] using Fintype.card_le_of_injective _ inj

/-- With one failed edge the left spine selects a row, and the destination
is fixed. Vary one digit per row. -/
theorem linear_states (dir : Bool) (h : 2*k ≤ n) (hk : 0 < k) (d : ℕ)
    {State : Type} [Fintype State]
    (enc : Cost (Fin n) → State) (dec : State → Edges (Fin n) → Set ℕ)
    (ok : ∀ D : Table k d, Sound dir false h hk 1 enc dec D) :
    d^k ≤ Fintype.card State := by
  let rep := fun (x : Fin k → Fin d) (i _ : Fin k) => x i
  have inj : Function.Injective (fun x : Fin k → Fin d => enc (label (rep x))) := by
    intro x y eq
    funext i
    exact distinguish (by decide) (ok (rep x)) (ok (rep y)) eq i (zero hk) (.inr rfl)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

/-- Convert a radix of 2^a labels per coordinate to the maximum length
of a binary code, allowing all lengths up to b. -/
theorem charge {a b m : ℕ} {State : Type} [Fintype State]
    (size : Fintype.card State < 2^(b+1)) (lb : (2^a)^m ≤ Fintype.card State) :
    a*m ≤ b := by
  rw [← pow_mul] at lb
  by_contra! small
  exact (Nat.not_le_of_lt size) ((Nat.pow_le_pow_right (by decide : 0 < 2) small).trans lb)

end VeryFaulty.Digits
