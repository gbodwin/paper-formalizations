import Network
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre E Cmd Cache
open CanonicalSegments DirectedPaths
variable {c : Config} {k : ℕ}

/-- State immediately before the destructive extraction loop. -/
def solved (c : Config) := act c setup (raw c)
def amtAt (c : Config) (x y : Node c) := rd (solved c) 7 (addr c x y)
def capAt (c : Config) (x y : Node c) := rd (solved c) 5 (addr c x y)
def gainAt (c : Config) (x y : Node c) := rd (solved c) 6 (addr c x y)
def labelAt (c : Config) (x : Node c) := rd (solved c) 8 (loc x)

theorem stable (c : Config) (b : ℕ) (hb : b=5 ∨ b=6) (i : ℕ) :
    rd (solved c) b i = rd (net c) b i := by
  rw [solved,setup,seq_act,seq_act,frame _ (doFor 3 1 width fun _ => ShortcutRAM.augment)
    _ (by rcases hb with rfl|rfl <;> decide)]
  rfl

theorem clear_amount (c : Config) (i : ℕ) : rd (net c) 7 i = 0 := by
  rw [net,frame _ _ _ (by decide)]
  exact zero_before _ _ (by decide) _

theorem cap_exact (ok : Valid c) (hn : 8 ≤ c.n) (x y : Node c) :
    capAt c x y = capacity (graph c) (slots c) x y := by
  rw [capAt,stable _ _ (by decide),net_exact ok hn _ (by decide)]
  simp [target]

theorem cost_exact (ok : Valid c) (hn : 8 ≤ c.n) (x y : Node c) :
    cost x y = -(gainAt c x y : ℤ) := by
  rw [gainAt,stable _ _ (by decide),net_exact ok hn _ (by decide)]
  classical
  by_cases h : markInput x y <;> simp [target,ChainCoverFlow.cost,h]

/-- Numerical postconditions for successive shortest augmentation.
All quantities refer to the real banks, with the raw indexing of Split. -/
structure Feasible (c : Config) (k : ℕ) : Prop where
  width : slots c = k
  bound : ∀ x y, amtAt c x y ≤ capAt c x y
  balance : ∀ x, (∑ y, amtAt c x y) + (if x = .sink then k else 0) =
    (∑ y, amtAt c y x) + (if x = .source then k else 0)

def Reduced (c : Config) (a : Node c → Node c → ℕ) : Prop := ∀ x y,
  (a x y < capAt c x y → labelAt c y + gainAt c x y ≤ labelAt c x) ∧
  (0 < a x y → labelAt c x ≤ labelAt c y + gainAt c x y)

theorem last_tight {a : Node c → Node c → ℕ} (p : Reduced c a)
    (tight : ∀ x y, a x y ≠ amtAt c x y → labelAt c x = labelAt c y + gainAt c x y) :
    Reduced c (amtAt c) := by
  intro x y
  by_cases eq : a x y = amtAt c x y
  · rw [← eq];exact p x y
  have e := tight x y eq
  exact ⟨fun _ => e.ge, fun _ => e.le⟩

def Feasible.flow (ok : Valid c) (hn : 8 ≤ c.n) (h : Feasible c k) :
    Flow (graph c) k k where
  amount := amtAt c
  bounded x y := (h.bound x y).trans (by rw [cap_exact ok hn,h.width])
  balance := h.balance

theorem Feasible.prices (ok : Valid c) (hn : 8 ≤ c.n) (h : Feasible c k)
    (p : Reduced c (amtAt c)) :
    (h.flow ok hn).PriceCertificate (fun x => labelAt c x) := by
  intro x y
  have t := p x y
  rw [cap_exact ok hn,h.width] at t
  simp only [Flow.reducedCost,cost_exact ok hn,Feasible.flow]
  constructor
  · intro e
    have := t.1 e
    omega
  · intro e
    have := t.2 e
    omega
end ShortcutRAM.Dense
