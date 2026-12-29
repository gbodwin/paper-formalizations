import DirectedCover
namespace ShortcutRAM.Components
open GreedyShortcuts ChainCoverFlow ChainCoverFlow.SparseInput DirectedPaths CanonicalSegments ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking
variable {n ell a b : ℕ} {es ds : List (ℕ × ℕ)} {s t : Fin n} {xs : List ℕ}

open WordRAM WordCodec PriceInput

/-- Read bank 13 in ascending address order into fresh word-addressed memory.
The base pays for loading the count and forming 3+2R'. The step pays for
a read, a write, the counter and loop control. -/
def pump (w : ℕ) (m : Mem) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => 0,16)
  | j+1 =>
    let r := pump w m j
    let a := j % 2^w
    (fun i => if i=a then rd m 13 a % 2^w else r.1 i,r.2+16)

def extent (m : Mem) := 3+2*rd m 13 2

theorem pump_cost (w : ℕ) (m : Mem) (k : ℕ) : (pump w m k).2=16*(1+k) := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [pump,ih];omega

theorem pump_contents (w : ℕ) (m : Mem) (k : ℕ) (hw : k<2^w)
    (fits : ∀ i<k, rd m 13 i<2^w) (i : ℕ) :
    (pump w m k).1 i = if i<k then rd m 13 i else 0 := by
  induction k with
  | zero => simp [pump]
  | succ j ih =>
    simp only [pump,Nat.mod_eq_of_lt (show j<2^w by omega),
      Nat.mod_eq_of_lt (fits j (by omega)),ih (by omega) (fun a ha => fits a (by omega))]
    split_ifs <;> first | omega | subst i;rfl

theorem pump_exact (c : ℕ) (hc : 1≤c) (m : Mem) :
    let w := wordSize c (tape m)
    pump w m (extent m) = (initMem (tape m),16*(1+(tape m).length)) := by
  intro w
  have len : (tape m).length=extent m := by simp [tape,extent]
  have hw : extent m<2^w := len ▸ Link.length_lt_two_pow_wordSize hc (tape m)
  have fits (i : ℕ) (hi : i<extent m) : rd m 13 i<2^w :=
    Link.mem_lt_two_pow_wordSize hc (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  apply Prod.ext
  · funext i
    rw [pump_contents w m _ hw fits]
    dsimp only [initMem]
    by_cases hi : i<extent m
    · have lt := hi
      rw [←len] at lt
      rw [ite_eq_left hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
      simp [tape]
    rw [ite_eq_right hi,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    rfl
  rw [len];exact pump_cost w m _

end ShortcutRAM.Components
