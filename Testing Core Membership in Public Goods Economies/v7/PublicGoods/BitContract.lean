import PublicGoods.CompactLP
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {d b h m : ℕ} {L : Job d}

def Legal (L : Job d) :=
  (∃ y z, Primal L y z) ∧ ∃ r ∈ L, r.1 = 1

theorem unit_legal {rs : List (Row d)} (hne : rs ≠ []) : Legal (unitJob rs) := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil rs hne
  have ho := solution (List.finRange d) rs
  exact ⟨⟨_,_,(unit_iff _ _ _).mpr ⟨ho.1,ho.2.2.2.1⟩⟩,
    ⟨(1,r),List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩⟩

def rankCap (d m : ℕ) := m+2*d+2
def ticketWidth (d m b : ℕ) := width (rankCap d m) b + width (rankCap d m) b + 1
def AllFields (P : ℚ → Prop) (t : Ticket L) :=
  P t.z ∧ (∀ j, P (t.x j)) ∧ (∀ i, P (t.w i)) ∧ ∀ j, P (t.u j)

instance (P : ℚ → Prop) [DecidablePred P] (t : Ticket L) : Decidable (AllFields P t) := by
  unfold AllFields
  infer_instance

def shortCheck (b : ℕ) (L : Job d) (t : Ticket L) :=
  decide (AllFields (Small (ticketWidth d L.length b)) t) && checkLP L t

def BasicPair (a b : ℕ) (x : ℚ) :=
  ∃ p q, Basic a b p ∧ Basic a b q ∧ x = p-q

/-- The solver contract only asks for optimal LP solutions with basic-sized coordinates.
The objective coordinate may be represented as the difference of two nonnegative variables. -/
def Standard (solveLP : ∀ {d : ℕ}, (L : Job d) → Ticket L) :=
  ∀ {d b : ℕ} (L : Job d), Legal L → light L b →
    Verify L (solveLP L) ∧ AllFields (BasicPair (rankCap d L.length) b) (solveLP L)

theorem ticketWidth_mono {d' m' b' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hb : b ≤ b') :
    ticketWidth d m b ≤ ticketWidth d' m' b' := by
  unfold ticketWidth width rankCap
  gcongr

theorem basicPair_small {x : ℚ} (hp : BasicPair (rankCap d m) b x) :
    Small (ticketWidth d m b) x := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hp
  exact (basic_width hp).sub (basic_width hq)

theorem AllFields.map {P Q : ℚ → Prop} {t : Ticket L} (h : AllFields P t)
    (f : ∀ x, P x → Q x) : AllFields Q t :=
  ⟨f _ h.1,fun i => f _ (h.2.1 i),fun i => f _ (h.2.2.1 i),fun i => f _ (h.2.2.2 i)⟩

theorem standard_checked {f : ∀ {d : ℕ}, (L : Job d) → Ticket L}
    (hf : Standard f) (hl : Legal L) (hb : light L b) :
    shortCheck b L (f L) = true ∧ AllFields (Small (ticketWidth d L.length b)) (f L) := by
  obtain ⟨hv,hq⟩ := hf L hl hb
  have hk := hq.map (Q := Small (ticketWidth d L.length b)) (fun _ => basicPair_small)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hk,decide_eq_true hv⟩,hk⟩

theorem shortCheck_sound {t : Ticket L} (h : shortCheck b L t = true) :
    Primal L (liftQ t.x) t.z ∧ ∀ y v, Primal L y v → v ≤ (t.z:ℝ) := by
  have hv : Verify L t := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact ⟨verified_primal hv,fun _ _ => optimal hv⟩

def jobBits (d m b : ℕ) := (d+m+b+3) + m*(d+2)*(2*b+3)
def ticketBits (d m b : ℕ) := (m+2*d+1)*(2*ticketWidth d m b+3)

theorem bit_mono {d' m' b' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hb : b ≤ b') :
    jobBits d m b ≤ jobBits d' m' b' ∧ ticketBits d m b ≤ ticketBits d' m' b' := by
  have hw := ticketWidth_mono hd hm hb
  unfold jobBits ticketBits
  constructor <;> gcongr

def partialWidth (n b c : ℕ) := n*(b+c+1)

theorem dot_prefix {n : ℕ} (s : Finset (Fin n)) {p q : QV n}
    (hp : ∀ i, Small b (p i)) (hq : ∀ i, Small h (q i)) :
    Small (partialWidth n b h) (∑ i ∈ s, p i*q i) := by
  apply (Small.total s _ (fun i _ => (hp i).mul (hq i))).mono
  exact Nat.mul_le_mul_right _ (by simpa using s.card_le_univ)

def compareCost (d m : ℕ) :=
  (m+2*d+1) + 2*d + m*(2*d+3) + m + d + (2*m+1) + d*(2*m+1) + (2*m+d+2)

theorem compareCost_bound (d m : ℕ) :
    compareCost d m ≤ 12*(m+1)*(d+1) := by
  unfold compareCost
  nlinarith
end PublicGoods.Exact.Bits
