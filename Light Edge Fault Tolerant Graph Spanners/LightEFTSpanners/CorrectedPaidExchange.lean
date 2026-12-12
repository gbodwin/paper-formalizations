import LightEFTSpanners.CorrectedPaidScan

/-! Instrument the two connectivity searches in a height exchange.
The table unit reserves scans for preparing the masks and endpoint
lookups, checking membership, and copying the replacement color row. -/
namespace LightEFTSpanners.Pack.Meter
open Finset
variable {n k m : ℕ} {E : Type*} [DecidableEq E]
  {G : Net (Fin n) E} {D : Finset E} {p : Paint E k}

def tableSlots (n m k : ℕ) := 64*(n+m+k+1)^2

def checks (G : Net (Fin n) E) (p : Paint E k) (e : E) (i : Fin k) :=
  let z := ask G (high p.level (p.tree i) (p.level e)) 1 (G e).1 (G e).2
  (!z.1,z.2)

def removeTest (G : Net (Fin n) E) (p : Paint E k) (e : E) (i : Fin k) (f : E) :=
  let z := ask G ((p.tree i).erase f) 1 (G e).1 (G e).2
  (decide (f ∈ p.tree i ∧ p.level f < p.level e) && !z.1,z.2)

def replace (G : Net (Fin n) E) (es : List E) (p : Paint E k) (e : E) (i : Fin k) :=
  let z := ask G (p.tree i) 1 (G e).1 (G e).2
  if z.1 then
    let y := seek (removeTest G p e i) es
    let out := match y.1 with
      | none => p
      | some f => load p i (insert e ((p.tree i).erase f))
    (out,z.2+y.2)
  else (load p i (insert e (p.tree i)),z.2)

def exchange (G : Net (Fin n) E) (es : List E) (p : Paint E k) (e : E) :=
  let z := seek (checks G p e) (List.finRange k)
  match z.1 with
  | none => (raise p e,z.2)
  | some i =>
    let w := replace G es p e i
    (w.1,z.2+w.2)

def scanSlots (length cost : ℕ) := 1+length*(2+cost)
def exchangeSlots (n m k : ℕ) :=
  let c := querySlots n m 1
  scanSlots k c + (c + scanSlots m c)

omit [DecidableEq E] in
theorem ask_bound (G : Net (Fin n) E) {T : Finset E} (ht : T.card ≤ m)
    (r : ℕ) (a b : Fin n) : (ask G T r a b).2 ≤ querySlots n m r := by
  apply (ask_spec G T r a b).2.trans
  unfold querySlots networkSlots
  gcongr

theorem exchange_spec {es : List E} (hp : Sound G D p) (hm : D.card ≤ es.length) (e : E) :
    (exchange G es p e).1 = improve es (canSpan G) p e ∧
      (exchange G es p e).2 ≤ exchangeSlots n es.length k := by
  have ht (i : Fin k) := (card_le_card (hp.sub i)).trans hm
  have ha := seek_spec (p:=checks G p e) (f:=blocked (canSpan G) p e)
    (c:=querySlots n es.length 1) (List.finRange k) (by
      intro i _
      exact ⟨congrArg Bool.not (ask_spec _ _ _ _ _).1,
        ask_bound G ((card_filter_le _ _).trans (ht i)) _ _ _⟩)
  obtain ⟨ha,hb⟩ := ha
  rw [List.length_finRange] at hb
  unfold exchange improve exchangeSlots scanSlots
  dsimp only
  rw [ha]
  cases hi : (List.finRange k).find? (blocked (canSpan G) p e) with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some i =>
    have hc := ask_bound G (ht i) 1 (G e).1 (G e).2
    obtain ⟨hd,he⟩ := seek_spec (p:=removeTest G p e i) (f:=movable (canSpan G) p e i)
      (c:=querySlots n es.length 1) es (by
        intro f _
        exact ⟨by simp only [removeTest,movable,canSpan,(ask_spec _ _ _ _ _).1],
          ask_bound G ((card_le_card (erase_subset _ _)).trans (ht i)) _ _ _⟩)
    dsimp only [replace]
    rw [(ask_spec _ _ _ _ _).1,hd]
    unfold canSpan
    split <;> exact ⟨rfl,by dsimp only; omega⟩

end LightEFTSpanners.Pack.Meter
