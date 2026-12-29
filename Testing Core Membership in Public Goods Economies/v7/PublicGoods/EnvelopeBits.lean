import PublicGoods.OpeningJobs
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {n k b d m : ℕ} {D : Data n k} {a : QV n} {L : Job d}

abbrev Provider := ∀ {d : ℕ}, (L : Job d) → Ticket L

def Budgeted (L : Job d) (m b : ℕ) := Legal L ∧ light L b ∧ L.length ≤ m
def bits (d m b : ℕ) := jobBits d m b + ticketBits d m b

def gr (n k : ℕ) := n*(k+1)+n
def gx (n k b : ℕ) := ticketWidth n (gr n k) (gainWidth n b)
def pr (n k : ℕ) := n*(k+1)+n*n
def pb (n k b : ℕ) := priceWidth n b (gx n k b)
def mw (n k b : ℕ) := matrixWidth (pr n k) (ticketWidth (n*n) (pr n k) (pb n k b))
def rr (n : ℕ) := 1+(3*n+n)
def rb (n k b : ℕ) := packWidth n (mw n k b) (gx n k b)
def opening (n k b : ℕ) := bits n n (floorWidth n b) + bits n (gr n k) (gainWidth n b)
def iteration (n k b : ℕ) := bits n (gr n k) (gainWidth n b) +
  bits (n*n) (pr n k) (pb n k b) + bits n (rr n) (rb n k b)
def communication (n k b : ℕ) := opening n k b + n*iteration n k b

variable {f : Provider}

theorem Budgeted.reply (h : Budgeted L m b) (hf : Standard f) :
    Verify L (f L) ∧ AllFields (Small (ticketWidth d m b)) (f L) ∧
    shortCheck b L (f L) = true ∧ bits d L.length b ≤ bits d m b := by
  obtain ⟨hc,hs⟩ := standard_checked hf h.1 h.2.1
  obtain ⟨hj,ht⟩ := bit_mono (le_refl d) h.2.2 (le_refl b)
  exact ⟨(hf L h.1 h.2.1).1,
    hs.map (fun _ he => he.mono (ticketWidth_mono le_rfl h.2.2 le_rfl)),hc,Nat.add_le_add hj ht⟩

theorem start_cost [NeZero n] (h : Input b D a) :
    Budgeted (floorJob D a) n (floorWidth n b) :=
  ⟨floor_legal _ _,(floor_width h).1,(floor_width h).2.le⟩

theorem gain_cost (h : Input b D a) {c : QV n} (hc : feasibleQ c)
    (hc' : ∀ i, Small b (c i)) {ids : List (Fin n)} (hn : ids ≠ []) (hi : ids.length ≤ n) :
    Budgeted (gainJob D a c ids) (gr n k) (gainWidth n b) := by
  obtain ⟨hl,he⟩ := gain_width h hc' ids
  exact ⟨gain_legal _ _ _ _ hc hn,hl,he.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)⟩

theorem price_cost (h : Input b D a) {x : QV n} (hx : ∀ i, Small (gx n k b) (x i))
    {ids : List (Fin n)} (hn : ids.toFinset.Nonempty) (hi : ids.length ≤ n) :
    Budgeted (priceJob D ids x) (pr n k) (pb n k b) := by
  obtain ⟨hl,he⟩ := price_width h.1 hx ids
  exact ⟨price_legal _ _ _ hn,hl,he.trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul hi hi))⟩

theorem pack_cost (hf : Standard f) {x : QV n} (hv : feasibleQ x)
    (hx : ∀ i, Small (gx n k b) (x i)) {ids : List (Fin n)} (hi : ids.length ≤ n)
    (hp : Budgeted (priceJob D ids x) (pr n k) (pb n k b)) :
    Budgeted (packJob ids (decode (grid D ids x) (f (priceJob D ids x))) x) (rr n) (rb n k b) := by
  have hw := decode_width D ids x _ (hp.reply hf).2.1.2.2.1 hp.2.2
  obtain ⟨hl,he⟩ := pack_width ids hw hx
  exact ⟨pack_legal _ _ _ hv,hl,he.le.trans (by unfold rr; omega)⟩
end PublicGoods.Exact.Bits
