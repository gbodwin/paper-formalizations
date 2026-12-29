import VFTEmulators.FirstNeighbors
namespace VFTEmulators.Fast
open Finset
variable {n t d f s : ℕ} {G : Graph (Fin n)} {x y : Fin n}
def width (n : ℕ) := Nat.clog 2 n
abbrev Bits (n : ℕ) := Fin (width n) → Bool
abbrev Draw (n : ℕ) := Bits n × Bits n
abbrev Coins (n t : ℕ) := Fin t → Draw n

def label (x : Fin n) : Bits n :=
  fun i => (BitVec.ofFin (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) n) x)).getLsbD i

theorem label_inj : Function.Injective (@label n) := by
  intro a b h
  apply Fin.castLE_injective (Nat.le_pow_clog (by decide : 1 < 2) n)
  exact congrArg BitVec.toFin (BitVec.eq_of_getLsbD_eq
    (x := BitVec.ofFin (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) n) a))
    (y := BitVec.ofFin (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) n) b))
    (fun i hi => congrFun h ⟨i,hi⟩))

def code (p : Fin n × Fin n) : Draw n := (label p.1,label p.2)

theorem code_inj : Function.Injective (@code n) :=
  fun _ _ eq => Prod.ext (label_inj (congrArg Prod.fst eq)) (label_inj (congrArg Prod.snd eq))

theorem words (hn : 0 < n) : Fintype.card (Draw n) ≤ 4*(n*n) := by
  have a : 2^width n ≤ 2*n := by
    by_cases g : 1 < n
    · have pos : 0 < width n := Nat.clog_pos (by decide) g
      have lt : 2^(width n-1) < n := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) g
      rw [show 2^width n = 2*2^(width n-1) by rw [← pow_succ',Nat.sub_add_cancel pos]]
      omega
    rw [show n = 1 by omega]
    decide
  simp only [Draw,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact (Nat.mul_le_mul a a).trans (by ring_nf; exact le_rfl)

noncomputable section
def added (w : Coins n t) : Graph (Fin n) :=
  (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ∃ i, w i = code p).image
    (fun p => s(p.1,p.2))

def result (G : Graph (Fin n)) (d : ℕ) (w : Coins n t) := core G d ∪ added w

variable {w : Coins n t}

theorem added_size (w : Coins n t) : (added w).card ≤ t := by
  let S := univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ∃ i, w i = code p
  have h : S.image code ⊆ univ.image w := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨i,e⟩ := (mem_filter.mp hp).2.2
    exact mem_image.mpr ⟨i,mem_univ _,e⟩
  have l := (card_le_card h).trans card_image_le
  rw [card_image_of_injective _ code_inj,card_fin] at l
  exact card_image_le.trans l

theorem added_iff : s(x,y) ∈ added w ↔
    x ≠ y ∧ ((∃ i, w i = code (x,y)) ∨ (∃ i, w i = code (y,x))) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    obtain ⟨ne,hit⟩ := (mem_filter.mp hp).2
    change s(a,b) = s(x,y) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ne,.inl hit⟩
    · exact ⟨Ne.symm ne,.inr hit⟩
  rintro ⟨ne,h|h⟩
  · exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,ne,h⟩,rfl⟩
  exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_univ _,Ne.symm ne,h⟩,Sym2.eq_swap⟩

theorem retained (w : Coins n t) (h : y ∈ row G d x) :
    Adj G x y ∧ Adj (result G d w) x y :=
  ⟨row_sub h,(row_sub h).1,mem_union.mpr (.inl (core_iff.mpr (.inl h)))⟩

theorem linked (G : Graph (Fin n)) (d : ℕ) {i : Fin t} (h : w i = code (x,y)) :
    x = y ∨ Adj (result G d w) x y := by
  by_cases e : x = y
  · exact .inl e
  exact .inr ⟨e,mem_union.mpr (.inr (added_iff.mpr ⟨e,.inl ⟨i,h⟩⟩))⟩
end
end VFTEmulators.Fast
