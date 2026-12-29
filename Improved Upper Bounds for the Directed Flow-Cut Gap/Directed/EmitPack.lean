import Directed.PolyLayout
namespace Directed.Emit
open Poly Height Finset
variable {I J : Type} {e n : ℕ}

def word (b a : ℕ) : Word b := ⟨a % 2^b, Nat.mod_lt _ (by positivity)⟩
def fraction (e : ℕ) (q : ℚ) : Fraction e :=
  (word _ q.num.natAbs,word _ q.den)

theorem unpack {q : ℚ} (h : Small (e+1) q) (a : 0 ≤ q) :
    readQ (fraction e q) = q := by
  have le : (2:ℕ)^(e+1) < 2^(e+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [readQ,fraction,word,Nat.mod_eq_of_lt (h.1.trans_lt le),Nat.mod_eq_of_lt (h.2.trans_lt le)]
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr a),Rat.num_div_den]

def slot (l : I ↪ Word (n+1)) (y : I → ℚ) (s : List I) (e : ℕ) (k : Fin n) : Record n e :=
  match s[k.val]? with
  | none => padding n e
  | some i => (l i,fraction e (y i))

theorem decode (l : I ↪ Word (n+1)) (y : I → ℚ) (s : List I)
    (sz : s.length ≤ n) (nd : s.Nodup) (mem : ∀ i, i ∈ s ↔ y i ≠ 0)
    (h : ∀ i, Small (e+1) (y i)) (a : ∀ i, 0 ≤ y i) :
    readY l (slot l y s e) = y := by
  classical
  funext i
  have skip (k : Fin n) (ne : s[k.val]? ≠ some i) :
      (if (slot l y s e k).1 = l i then readQ (slot l y s e k).2 else 0) = 0 := by
    unfold slot
    cases eq : s[k.val]? with
    | none => exact pad_zero l i
    | some j =>
      exact ite_eq_right (fun u => ne (eq.trans (congrArg some (l.injective u))))
  unfold readY
  by_cases hi : i ∈ s
  · have b := List.idxOf_lt_length_iff.mpr hi
    let k : Fin n := ⟨s.idxOf i,b.trans_le sz⟩
    have eq : s[k.val]? = some i := List.getElem?_idxOf hi
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp only [slot,eq,↓reduceIte]
      exact unpack (h i) (a i)
    intro j _ ne
    apply skip
    intro t
    exact ne (Fin.ext ((List.Nodup.getElem?_inj b nd).mp (eq.trans t.symm)).symm)
  have z : y i = 0 := by_contradiction fun m => hi ((mem i).mpr m)
  rw [z]
  exact sum_eq_zero fun k _ => skip k fun eq => hi (List.mem_of_getElem? eq)

def pack [Fintype I] [LinearOrder I] (l : I ↪ Word (n+1)) (e : ℕ) (x : J → ℚ) (y : I → ℚ) :
    Packet J n e :=
  let s := (Poly.supp y).sort (· ≤ ·)
  (fun j => fraction e (x j),slot l y s e)

theorem pack_spec [Fintype I] [LinearOrder I] (l : I ↪ Word (n+1)) {x : J → ℚ} {y : I → ℚ}
    (hx : ∀ j, Small (e+1) (x j)) (hy : ∀ i, Small (e+1) (y i))
    (a : ∀ j, 0 ≤ x j) (b : ∀ i, 0 ≤ y i) (s : (Poly.supp y).card ≤ n) :
    let p := pack l e x y
    readX p = x ∧ readY l p.2 = y :=
  ⟨funext fun j => unpack (hx j) (a j),
    decode l y ((Poly.supp y).sort (· ≤ ·)) (by rwa [length_sort]) (sort_nodup _ _)
      (by simp [Poly.supp]) hy b⟩
end Directed.Emit
