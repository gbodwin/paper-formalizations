import PolynomialVFT.Nested
namespace PolynomialVFT.Conditional
open Finset
variable {q n k L u b : ℕ}

/-- Use the same packets with the four-swap decoder. Budget eight units per
level (quotient and remainder counted separately, decrement, two
comparisons and control) plus the quotient, remainder and modular addition. -/
def decode (q : ℕ) (p : Packet) (x : ℕ) :=
  let z := accumulate q p.2 (x/q)
  (nested 4 q p.1 ((x%q+z.1)%q),z.2+36)

def marked (z : Batch q) (i x : ℕ) := nested 4 q i (raw (row z i) x).val

theorem evaluated [NeZero q] (z : Batch q) (i x : ℕ) :
    decode q (i,fields (row z i)) x = (marked z i x,7*(row z i).length+36) := by
  simp [decode,acc_spec,marked,raw,ZMod.val_add,ZMod.val_natCast]

theorem marked_eq [NeZero q] (z : Batch q) (i x y : ℕ) :
    marked z i x = marked z i y ↔ raw (row z i) x = raw (row z i) y := by
  unfold marked
  rw [(nested_inj _ _ _).eq_iff,(ZMod.val_injective q).eq_iff]

theorem marked_distinct (hq : 5 ≤ q) (hn : q ≤ n) (hk : k ≤ slots 4 q) (z : Batch q) :
    Function.Injective (fun i : Fin k => fun x : Fin n => marked z i.val x.val) := by
  have : NeZero q := ⟨by omega⟩
  intro i j he
  apply Fin.ext
  apply recover (by omega : 4 ≤ q) (i.isLt.trans_le hk) (j.isLt.trans_le hk)
  intro x hx
  have h := congrFun he (⟨x,hx.trans_le hn⟩ : Fin n)
  simpa only [marked,first_block _ hx,ZMod.val_natCast_of_lt hx] using h

theorem marked_bucket [NeZero q] (z : Batch q) (i y : ℕ) :
    count (fun x : Fin n => marked z i x.val = y) ≤ (n-1)/q+1 := by
  rw [count_def,← Fintype.card_fin ((n-1)/q+1),← card_univ]
  apply card_le_card_of_injOn (fun x : Fin n => (⟨x.val/q,
    Nat.lt_succ_of_le (Nat.div_le_div_right (by have := x.isLt;omega))⟩ : Fin ((n-1)/q+1)))
  · exact fun _ _ => mem_univ _
  intro x hx a ha he
  have hh : x.val/q = a.val/q := congrArg Fin.val he
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm
  exact Fin.ext (single (row z i) hh ((marked_eq z i _ _).mp ht))

/-- The maps under test use only the exported list and the new evaluator. -/
def Decoded (q n k L b : ℕ) (P : List Packet) :=
  P.length = k ∧
  let h := fun i : Fin P.length => fun x : Fin n => (decode q P[i] x.val).1
  Function.Injective h ∧
  (∀ i : Fin P.length, P[i].1 = i.val ∧ P[i].2.length = L ∧
    (∀ a ∈ P[i].2, a < q) ∧ ∀ x, h i x < q ∧ (decode q P[i] x.val).2 = 7*L+36) ∧
  (∀ x y, x ≠ y → count (fun i => h i x = h i y) < b) ∧
  ∀ i y, count (fun x => h i x = y) ≤ (n-1)/q+1

theorem relabel (hq : 5 ≤ q) (hn : q ≤ n) (hl : n ≤ q*2^L)
    (hk : k ≤ slots 4 q) (hb : 0 < b) (ht : passes q n u k b) :
    Decoded q n k L b (save (train q n u L k)) := by
  have : NeZero q := ⟨by omega⟩
  let z := train q n u L k
  have hr : z.rows.length = k := (invariant u hl k).2.2.1
  have hs : (save z).length = k := by simp [save,hr]
  let h := fun i : Fin (save z).length => fun x : Fin n => (decode q (save z)[i] x.val).1
  have hg (i : Fin (save z).length) : (save z)[i] = (i.val,fields (row z i.val)) := by
    have hw := saved z (show i.val < z.rows.length by rw [hr,← hs]; exact i.isLt)
    rw [List.getElem?_eq_getElem i.isLt] at hw
    exact Option.some.inj hw
  have hh (i : Fin (save z).length) (x : Fin n) : h i x = marked z i.val x.val := by
    unfold h
    rw [hg,evaluated]
  refine ⟨hs,?_,?_,?_,?_⟩
  · change Function.Injective h
    simp_rw [show h = fun i x => marked z i.val x.val from funext fun i => funext (hh i)]
    exact marked_distinct hq hn (hs.le.trans hk) z
  · intro i
    have hw : (row z i.val).length = L := at_row u hl k ⟨i.val,i.isLt.trans_le hs.le⟩
    rw [hg]
    refine ⟨rfl,by simp [fields,hw],?_,?_⟩
    · intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact v.val_lt
    · intro x
      change h i x < q ∧ _
      rw [hh,evaluated,hw]
      exact ⟨nested_lt (by omega) (ZMod.val_lt _) _,rfl⟩
  · intro x y he
    change count (fun i => h i x = h i y) < b
    simp_rw [hh,marked_eq]
    have bound (j : ℕ) (hj : j = k) :
        count (fun i : Fin j => raw (row z i.val) x.val = raw (row z i.val) y.val) < b := by
      subst j
      exact sufficient hl hb ht x y he
    exact bound _ hs
  · intro i y
    change count (fun x => h i x = y) ≤ _
    simp_rw [hh]
    exact marked_bucket z i.val y

end PolynomialVFT.Conditional
