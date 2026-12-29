import Amplification
open Finset
namespace Extension.Tokens

/-- One round under separate bounds on the predecessor and successor lists.
At each predecessor the assigned amounts differ by at most one. -/
theorem balanced {α m M : ℕ} (ha : 0 < α)
    {U : Type} (incoming : Finset U) (choices : U → Finset U) (v : U)
    (amount : U → U → ℕ)
    (degree : α ≤ incoming.card ∧ incoming.card ≤ 2*α)
    (out : ∀ u ∈ incoming, α ≤ (choices u).card ∧ (choices u).card ≤ 2*α)
    (edge : ∀ u ∈ incoming, v ∈ choices u)
    (even : ∀ u ∈ incoming, ∀ a ∈ choices u, ∀ b ∈ choices u,
       amount u a ≤ amount u b + 1)
    (budget : ∀ u ∈ incoming, 2*m*α ≤ ∑ a ∈ choices u, amount u a ∧
       ∑ a ∈ choices u, amount u a ≤ M*α) :
    m*α ≤ ∑ u ∈ incoming, amount u v ∧
      ∑ u ∈ incoming, amount u v ≤ 2*M*α := by
  have bounds (u) (hu : u ∈ incoming) : m ≤ amount u v ∧ amount u v ≤ M := by
    have _h := ha.trans_le (out u hu).1
    constructor
    · by_contra! bad
      have lt : ∑ a ∈ choices u, amount u a < ∑ _a ∈ choices u, m :=
        sum_lt_sum (fun a he => (even u hu a he v (edge u hu)).trans bad)
          ⟨v,edge u hu,bad⟩
      rw [sum_const,smul_eq_mul] at lt
      have t := (budget u hu).1.trans_lt (lt.trans_le (Nat.mul_le_mul_right m (out u hu).2))
      exact (ne_of_lt t) (by ring)
    · by_contra! bad
      have lt : ∑ _a ∈ choices u, M < ∑ a ∈ choices u, amount u a :=
        sum_lt_sum (fun a he => by have := even u hu v (edge u hu) a he; omega)
          ⟨v,edge u hu,bad⟩
      rw [sum_const,smul_eq_mul] at lt
      have t := (Nat.mul_le_mul_right M (out u hu).1).trans_lt (lt.trans_le (budget u hu).2)
      exact (ne_of_lt t) (mul_comm ..)
  constructor
  · have t := sum_le_sum (s := incoming) (fun u hu => (bounds u hu).1)
    rw [sum_const,smul_eq_mul,mul_comm] at t
    exact (Nat.mul_le_mul_left m degree.1).trans t
  · have t := sum_le_sum (s := incoming) (fun u hu => (bounds u hu).2)
    rw [sum_const,smul_eq_mul] at t
    exact (t.trans (Nat.mul_le_mul_right M degree.2)).trans_eq (by ring)

/-- A directed K₃,₃. Left zero sends to all three right vertices.
The other two left vertices each send only to their matching right vertex. -/
def row : Fin 6 → Finset (Fin 6)
  | 0 => {3,4,5}
  | 1 => {4}
  | 2 => {5}
  | 3 => {1,2}
  | 4 => {2}
  | 5 => {1}

def pred (v : Fin 6) := univ.filter (fun u => v ∈ row u)

theorem incidence_fails :
    (∀ v, (row v).card + (pred v).card = 3 ∧ (row v).Nonempty) ∧
    (∀ x y, y ∈ row x → x ∉ row y ∧ (x.val < 3 ↔ 3 ≤ y.val)) ∧
    (pred 0).card = 0 := by decide

/-- α = 2, k = 1 gives four tokens at each vertex. This specifies a legal
balanced split if the literal all-different instruction is relaxed. -/
def flow (u v : Fin 6) : ℕ :=
  if v ∈ row u then (if u = 0 then (if v = 3 then 2 else 1)
    else if u = 3 then 2 else 4) else 0

theorem round_fails :
    (∀ u, (∑ v ∈ row u, flow u v) = 4 ∧
       ∀ a ∈ row u, ∀ b ∈ row u, flow u a ≤ flow u b + 1) ∧
    (∑ u ∈ pred 0, flow u 0) < 2^(1-0-1)*2 := by decide

/-- Cyclic numbering of the oriented K₄,₄ in the independent review.
Even 2i is left i, odd 2i+1 is right i. -/
def dest (x : Fin 8) (i : Fin 2) : Fin 8 := ⟨(x.val+1+2*i.val)%8,by omega⟩
theorem regular :
    (∀ x i j, dest x i = dest x j → i = j) ∧
    (∀ x i j, dest (dest x i) j ≠ x) ∧
    (∀ x i, (dest x i).val % 2 ≠ x.val % 2) ∧
    (∀ y, (univ.filter fun x => ∃ i, dest x i = y).card = 2) := by decide

abbrev Request := (Fin 8 × Fin 8) × (Fin 2 × Fin 2)
abbrev Token := Request × Fin 2
abbrev Layer := Fin 8 × (Fin 8 × Fin 2)
def endpoints (p : Request) :=
  (p.1,(dest p.1.1 p.2.1,dest p.1.2 p.2.2))
lemma unique : Function.Injective endpoints := by
  rintro ⟨⟨x,y⟩,⟨a,b⟩⟩ ⟨⟨x',y'⟩,⟨a',b'⟩⟩ h
  simp only [endpoints,Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl,rfl⟩,e,f⟩
  rw [regular.1 _ _ _ e,regular.1 _ _ _ f]

/-- Eight tokens per start are indexed by the two choices and one extra bit.
Each first choice receives four. For either second choice exactly two remain. -/
theorem split_counts :
    (∀ a : Fin 2, (univ.filter fun p : Fin 2 × Fin 2 × Fin 2 => p.1 = a).card = 4) ∧
    (∀ a b : Fin 2, (univ.filter fun p : Fin 2 × Fin 2 × Fin 2 =>
      p.1 = a ∧ p.2.1 = b).card = 2) := by decide

theorem cannot_assign :
    Fintype.card Token = 512 ∧ (univ.image endpoints).card = 256 ∧
    Fintype.card Layer = 128 ∧
    ¬∃ f : Request → Layer, Function.Injective f := by
  rw [card_image_of_injective _ unique,card_univ]
  simp only [Token,Request,Layer,Fintype.card_prod,Fintype.card_fin]
  refine ⟨trivial,trivial,trivial,?_⟩
  rintro ⟨f,hf⟩
  have h := Fintype.card_le_of_injective f hf
  simp at h

theorem floor_failures :
    1/(2*1) = (0 : ℕ) ∧ 1/(2*2) = (0 : ℕ) ∧
      3/(7/(2*2)) + 4/(7/(2*2)) > (3*2 : ℕ) := by decide
end Extension.Tokens
