import PolynomialVFT.Algorithmic
namespace PolynomialVFT.Conditional
variable {q n D k L u b : ℕ}

/-- A standalone map is specified by its output tag and ordinary natural
shift digits. The weight table is not part of the serialized object. -/
abbrev Packet := ℕ × List ℕ

def save (z : Batch q) : List Packet := z.rows.mapIdx (fun i w => (i,fields w))

def lookup (q : ℕ) (p : Packet) (x : ℕ) := execute q p.1 p.2 x

def make (q n D : ℕ) := save (construct q n D)

theorem saved (z : Batch q) {i : ℕ} (hi : i < z.rows.length) :
    (save z)[i]? = some (i,fields (row z i)) := by
  simp [save,row,List.getElem?_eq_getElem hi]

/-- All conclusions concern the evaluated natural numbers, including the
distinctness of the functions themselves. The caller may retain only packets. -/
def Delivered (q n k L b : ℕ) (P : List Packet) :=
  P.length = k ∧
  ∀ hk : P.length = k,
  let get := fun i : Fin k => P[i.val]'(hk.symm ▸ i.isLt)
  let h := fun i : Fin k => fun x : Fin n => (lookup q (get i) x.val).1
  Function.Injective h ∧
  (∀ i, (get i).1 = i.val ∧ (get i).2.length = L ∧
    (∀ a ∈ (get i).2, a < q) ∧ ∀ x, h i x < q ∧ (lookup q (get i) x.val).2 = 7*L+16) ∧
  (∀ x y, x ≠ y → count (fun i => h i x = h i y) < b) ∧
  ∀ i y, count (fun x => h i x = y) ≤ (n-1)/q+1

theorem delivery (hq : 2 ≤ q) (hn : q ≤ n) (hl : n ≤ q*2^L)
    (hk : k ≤ (q/2)^2) (hb : 0 < b) (ht : passes q n u k b) :
    Delivered q n k L b (save (train q n u L k)) := by
  have : NeZero q := ⟨by omega⟩
  let z := train q n u L k
  obtain ⟨hi,hc,hf,_,hr,he⟩ := certified hq hn hl hk hb ht
  refine ⟨by simp [save,hr],?_⟩
  intro hlen
  let get := fun i : Fin k => (save z)[i.val]'(hlen.symm ▸ i.isLt)
  let H := family (n := n) (k := k) z
  have hg (i : Fin k) : get i = (i.val,fields (row z i.val)) := by
    have hw := saved z (show i.val < z.rows.length by rw [hr]; exact i.isLt)
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt)] at hw
    exact Option.some.inj hw
  have hv (i : Fin k) (x : Fin n) : lookup q (get i) x.val = ((H i x).val,7*L+16) := by
    rw [hg]
    exact (he i).2.2 x
  let f := fun i : Fin k => fun x : Fin n => (lookup q (get i) x.val).1
  have eq (i x) : f i x = (H i x).val := congrArg Prod.fst (hv i x)
  change Function.Injective f ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    apply hi
    funext x
    apply ZMod.val_injective
    exact (eq i x).symm.trans ((congrFun hij x).trans (eq j x))
  · intro i
    refine ⟨congrArg Prod.fst (hg i),?_,?_,fun x => ?_⟩
    · change (get i).2.length = L
      rw [hg]
      exact (he i).1
    · change ∀ a ∈ (get i).2, a < q
      rw [hg]
      exact (he i).2.1
    · exact ⟨(eq i x).trans_lt (H i x).val_lt,congrArg Prod.snd (hv i x)⟩
  · intro x y hxy
    change count (fun i => f i x = f i y) < b
    rw [count_congr (Q := fun i => H i x = H i y) (fun i => by
      rw [eq,eq]; exact (ZMod.val_injective q).eq_iff)]
    exact hc x y hxy
  · intro i y
    change count (fun x => f i x = y) ≤ _
    refine le_trans (count_mono ?_) (hf i (y : ZMod q))
    intro x hx
    change f i x = y at hx
    rw [← hx,eq,ZMod.natCast_zmod_val]

theorem exported (hq : 64 ≤ q) (hn : q ≤ n) (hd : 16 ≤ D)
    (hs : q ≤ D^3) (hvol : n ≤ q^D) :
    Delivered q n (12*q) (bits q n) (12*D+1) (make q n D) :=
  delivery (by omega) hn (capacity_bits (by omega) n) (room hq)
    (by omega) (capacity (by omega) hd hs hvol)

theorem polynomial (hq : 1 < q) (hn : q ≤ n) (D : ℕ) :
    (construct q n D).visits ≤ 25*n^5 := by
  have hh : bits q n ≤ n := (few_bits q n).trans (Nat.log_lt_self 2 (by omega))
  apply (work hq (capacity_bits (by omega) n) (D-1)).trans
  unfold budget
  have h1 : bits q n*q+1 ≤ 2*n^2 := by
    have h := Nat.mul_le_mul hh hn
    nlinarith only [h,show 1 ≤ n^2 from (show 1 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)]
  have h2 : 1+12*q*(bits q n*q+1) ≤ 25*n^3 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hn) h1
    nlinarith only [h,show 1 ≤ n^3 from (show 1 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)]
  exact (Nat.mul_le_mul_right _ h2).trans (le_of_eq (by ring))

end PolynomialVFT.Conditional
