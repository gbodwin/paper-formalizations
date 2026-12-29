import WTLoops
open Finset
namespace GraphRegularity.WT
open Machine Cost TableRun
variable {V : Type} [Fintype V] [DecidableEq V] {n r a c q d : ℕ}
variable (e : Fin n ≃ V)

/-- Fetch each mask once before creating its two arrays. This also handles
ordered lists obtained by repeated Fin.snoc rather than random access. -/
@[noinline] def storeMask (C : Cut V) : Row n × Row n :=
  (Vector.ofFn (fun i => C.1 (e i)), Vector.ofFn (fun i => C.2 (e i)))

@[noinline] def storeMasks (C : Fin r → Cut V) :=
  Vector.ofFn (fun j => storeMask e (C j))

@[noinline] def freeze (Z : Data V) : Data V :=
  let W := Vector.ofFn (fun i => Z.w (e i))
  let M := storeMasks e Z.masks
  ⟨Z.len,fun v => W[e.symm v],fun j =>
    (fun v => M[j].1[e.symm v],fun v => M[j].2[e.symm v])⟩

omit [Fintype V] [DecidableEq V] in
theorem freeze_eq (Z : Data V) : freeze e Z = Z := by
  cases Z with
  | mk r w C =>
    have x : (fun v => (Vector.ofFn (fun i => w (e i)))[e.symm v]) = w := by
      funext v; simp
    unfold freeze
    dsimp only
    rw [x]
    congr 1
    funext j
    apply Prod.ext <;> funext v <;> simp [storeMasks,storeMask]

omit [Fintype V] [DecidableEq V] in
theorem cache_eq (Z : Option (Data V)) : Z.map (freeze e) = Z := by
  cases Z <;> simp [freeze_eq]

/-- Denote by m the access cost of a stored mask pair by its index j.
The two individual Boolean functions and the weight vector are read by
coordinate. Only the initial transfer pays for the index retrieval. -/
def transfer (n m : ℕ) := 10*n+5+n*(m+20*n+8)
def initCost (n m : ℕ) (Z : Option (Data V)) :=
  match Z with
  | none => 1
  | some z => 10*n+5+z.len*(m+20*n+8)

omit [Fintype V] [DecidableEq V] in
theorem transfer_le (m : ℕ) {Z : Option (Data V)} (h : Ready n a c q Z) :
    initCost n m Z ≤ transfer n m := by
  cases Z with
  | none => simp [initCost,transfer]; omega
  | some z =>
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h.2.2.1) _

variable (v : V) (xs : List V) (B : V × V → ℚ) (ok : ℕ → Bool) (b : Bool)
def cached (a m : ℕ) (Z : Option (Data V)) : Timed (Row n) :=
  let t := executeWords e v xs B ok b a (Z.map (freeze e))
  (t.1,initCost n m Z+t.2)

def loopCached (a m : ℕ) (Z : Option (Data V)) : Timed (Row n) :=
  let f := route e B
  let t := if f.1 then cached e v xs B ok b a m Z else padWords e xs B a ok b
  (t.1,f.2+t.2)

omit [Fintype V] [DecidableEq V] in
theorem cached_ok (m : ℕ) {Z : Option (Data V)} (h : Ready n a c q Z) :
    let t := cached e v xs B ok b a m Z
    let u := executeWords e v xs B ok b a Z
    t.1 = u.1 ∧ t.2 ≤ transfer n m+u.2 := by
  unfold cached
  rw [cache_eq]
  exact ⟨rfl,Nat.add_le_add_right (transfer_le m h) _⟩

omit [Fintype V] [DecidableEq V] in
theorem loopCached_ok (m : ℕ) {Z : Option (Data V)}
    (h : (route e B).1 → Ready n a c q Z) :
    let t := loopCached e v xs B ok b a m Z
    let u := loopWords e v xs B ok b a Z
    t.1 = u.1 ∧ t.2 ≤ transfer n m+u.2 := by
  unfold loopCached loopWords
  dsimp only
  split
  next dp =>
    obtain ⟨eq,g⟩ := cached_ok e v xs B ok b m (h dp)
    exact ⟨eq,by omega⟩
  exact ⟨rfl,Nat.le_add_left _ _⟩

end GraphRegularity.WT
