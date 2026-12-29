import VFTEmulators.Frozen
namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
  {G : Graph V} {w : Weight V} {s : Ledger V} {f t T b k : ℕ}

/-- First edge, direction, number of subsequent steps and a padded word of bucket choices. -/
abbrev Slot (V : Type*) (b k : ℕ) :=
  Sym2 V × Bool × Fin k × (Fin (k-1) → Fin b)

def visit (h : List (Sym2 V)) (b : ℕ) :
    V → Sym2 V → List (Fin b) → Option V
  | v, _, [] => some v
  | v, e, i :: is => do
      let inc := h.filter fun a => decide (v ∈ a)
      let a ← inc[bucket b h v e*b + i.val]?
      let p := orientation a
      let y := if v = p.1 then p.2 else p.1
      visit h b y a is

def readSlot (h : List (Sym2 V)) (q : Slot V b k) : Option (V × V) := do
  if q.1 ∈ h then
    let p := orientation q.1
    let (x,y) := if q.2.1 then p else p.swap
    let z ← visit h b y q.1 ((List.ofFn q.2.2.2).take q.2.2.1.val)
    return (x,z)
  else none

open scoped Classical in
def issued (b k : ℕ) (h : List (Sym2 V)) : Finset (Slot V b k) :=
  (h.toFinset ×ˢ univ).filter fun q => ∃ u : List (Sym2 V), u <+: h ∧ (readSlot u q).isSome

omit [Fintype V] in
theorem issued_mono {h h' : List (Sym2 V)} (pre : h <+: h') :
    issued b k h ⊆ issued b k h' := by
  classical
  intro q hq
  obtain ⟨m,u,hu,y⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨List.mem_toFinset.mpr (pre.subset (List.mem_toFinset.mp (mem_product.mp m).1)),
    mem_univ _⟩,u,hu.trans pre,y⟩

omit [Fintype V] in
theorem issued_bound (h : List (Sym2 V)) :
    (issued b k h).card ≤ h.toFinset.card*(2*(k*b^(k-1))) := by
  classical
  unfold issued
  apply (card_filter_le ..).trans
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]

def bill (h : List (Sym2 V)) (q : Slot V b k) :=
  (readSlot h q).getD (orientation q.1)

def localCharges (b k : ℕ) : Charges V :=
  fun h e p => ((issued b k (h ++ [e]) \ issued b k h).filter fun q =>
    bill (h ++ [e]) q = p).card

theorem settled (record : Recorded G w f t T (localCharges b k) s) :
    ∑ p, s.2 p = (issued b k s.1).card := by
  induction record with
  | start => simp [issued]
  | @add h e _ _ ih =>
    simp only [book,Pi.add_apply,localCharges,sum_add_distrib,ih]
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [mem_univ,filter_true]
    rw [add_comm]
    exact card_sdiff_add_card_eq_card (issued_mono (List.prefix_append h.1 [e]))

theorem local_pool (record : Recorded G w f t T (localCharges b k) s) :
    Fintype.card (Token s.2) ≤ s.1.toFinset.card*(2*(k*b^(k-1)))+1 := by
  rw [pool_size,settled record]
  exact Nat.succ_le_succ (issued_bound _)

theorem pool_budget {m d U n : ℕ} (hd : 0 < d)
    (bound : U ≤ m*(2*(k*(16*k*d)^(k-1)))+1) :
    (U/(f*d^(k-1))+1)*rounds n f ≤
      (m*(2*(k*(16*k)^(k-1)))+1+f)*(6*Nat.clog 2 (n+1)) := by
  let z := m*(2*(k*(16*k)^(k-1)))
  have le : U/(f*d^(k-1))*f ≤ z+1 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hd (k-1))
    calc
      _ = U/(f*d^(k-1)) * (f*d^(k-1)) := by ring
      _ ≤ U := Nat.div_mul_le_self _ _
      _ ≤ m*(2*(k*(16*k*d)^(k-1)))+1 := bound
      _ = z*d^(k-1)+1 := by unfold z; rw [mul_pow]; ring
      _ ≤ (z+1)*d^(k-1) := by
        rw [add_mul,one_mul]
        exact Nat.add_le_add_left (pow_pos hd _) _
  unfold rounds
  rw [show (U/(f*d^(k-1))+1)*(Nat.clog 2 (n+1)*(6*f)) =
    (U/(f*d^(k-1))*f+f)*(6*Nat.clog 2 (n+1)) by ring]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right le _)

open scoped ENNReal
local notation "N" => Fintype.card V

def amended (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k d : ℕ) :=
  frozen G W f (2*k-1) (f*d^(k-1)) (localCharges (16*k*d) k)

def addedCap (n m f k : ℕ) :=
  (m*(2*(k*(16*k)^(k-1)))+1+f)*(6*Nat.clog 2 (n+1))

theorem amended_guarantee {d : ℕ} (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hd : 0 < d) (hn : 0 < N) :
    let result := amended G W f k d
    let H := result.1.toFinset
    let Ω := Tape (Token result.2) (batch result.2 (f*d^(k-1))) (rounds N f)
    ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
      (∀ a : Ω, (augment H a).card ≤ H.card+addedCap N H.card f k) ∧
      (∀ a ∉ B, Emulator G (augment H a) (undirected W) f (2*k-1)) ∧ ∃ a, a ∉ B := by
  intro result H Ω
  have ht : 0 < 2*k-1 := by omega
  have hT : 0 < f*d^(k-1) := Nat.mul_pos hf (pow_pos hd _)
  have record : Recorded G (undirected W) f (2*k-1) (f*d^(k-1))
      (localCharges (16*k*d) k) result := frozen_record ..
  obtain ⟨B,hp,size,ok,existsA⟩ := randomized_deferred ht hT hf hn
    (frozen_deferred G W f (f*d^(k-1)) (localCharges (16*k*d) k) ht)
  exact ⟨B,hp,fun a => (size a).trans (Nat.add_le_add_left
    (pool_budget hd (local_pool record)) H.card),ok,existsA⟩

end
end VFTEmulators
