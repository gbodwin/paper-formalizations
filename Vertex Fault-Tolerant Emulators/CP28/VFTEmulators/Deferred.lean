import VFTEmulators.Cases
import Mathlib.Data.Fintype.Sigma
namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G H J : Graph V}
  {w : Weight V} {C : V × V → ℕ} {f t T : ℕ} {x y : V} {F : Finset V}

open scoped Classical in
def useful (G H : Graph V) (w : Weight V) (t : ℕ) (F : Finset V) (x y : V) :=
  univ.filter fun p : V × V => p.1 ≠ p.2 ∧
    cost G (insert s(p.1,p.2) H) w F x y ≤ t*w x y

theorem useful_iff {p : V × V} :
    p ∈ useful G H w t F x y ↔ p.1 ≠ p.2 ∧
    cost G (insert s(p.1,p.2) H) w F x y ≤ t*w x y := by simp [useful]

theorem useful_mono (h : H ⊆ J) :
    useful G H w t F x y ⊆ useful G J w t F x y := by
  intro p hp
  obtain ⟨ne,le⟩ := useful_iff.mp hp
  exact useful_iff.mpr ⟨ne,(antitone (insert_subset_insert _ h) _ F x y).trans le⟩

def mass (G H : Graph V) (w : Weight V) (C : V × V → ℕ) (t : ℕ)
    (F : Finset V) (x y : V) := ∑ p ∈ useful G H w t F x y, C p

def deferred (G H : Graph V) (w : Weight V) (C : V × V → ℕ) (f t T : ℕ) :=
  ∀ F : Finset V, F.card ≤ f → ∀ x y, x ∉ F → y ∉ F → Adj G x y →
    cost G H w F x y ≤ t*w x y ∨ T ≤ mass G H w C t F x y

abbrev Token (C : V × V → ℕ) := Option (Σ p : V × V, Fin (C p))

def tokens (C : V × V → ℕ) (S : Finset (V × V)) : Finset (Token C) :=
  (S.sigma fun p => (univ : Finset (Fin (C p)))).image some

omit [Fintype V] in
theorem tokens_size (C : V × V → ℕ) (S : Finset (V × V)) :
    (tokens C S).card = ∑ p ∈ S, C p := by
  rw [tokens,card_image_of_injective _ (fun _ _ h => Option.some.inj h),card_sigma]
  simp

omit [DecidableEq V] in
theorem pool_size (C : V × V → ℕ) :
    Fintype.card (Token C) = (∑ p, C p)+1 := by
  simp only [Token,Fintype.card_option,Fintype.card_sigma,Fintype.card_fin]

def box (G H : Graph V) (w : Weight V) (C : V × V → ℕ) (t : ℕ) (i : Index V f) :=
  tokens C (useful G H w t (decode i.1) i.2.1 i.2.2)

def oneLink : Token C → Graph V
  | none => ∅
  | some a => if a.1.1 = a.1.2 then ∅ else {s(a.1.1,a.1.2)}

def augment {b r : ℕ} (H : Graph V) (a : Tape (Token C) b r) :=
  H ∪ univ.biUnion fun i => oneLink (a i)

omit [Fintype V] in
theorem augment_size {b r : ℕ} (H : Graph V) (a : Tape (Token C) b r) :
    (augment H a).card ≤ H.card+b*r := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  have le : ∀ i, (oneLink (a i)).card ≤ 1 := by
    intro i
    cases a i with
    | none => simp [oneLink]
    | some x => simp only [oneLink]; split <;> simp
  simpa using sum_le_card_nsmul univ _ 1 (fun i _ => le i)

def batch (C : V × V → ℕ) (T : ℕ) := Fintype.card (Token C) / T + 1

theorem deferred_good (ht : 0 < t) (hT : 0 < T) (h : deferred G H w C f t T)
    {r : ℕ} {a : Tape (Token C) (batch C T) r}
    (good : a ∉ bad (batch C T) r (box G H w C t (f := f))) :
    Emulator G (augment H a) w f t := by
  apply of_edges ht
  intro F hf x y hx hy g
  rcases h F hf x y hx hy g with short | enough
  · exact (antitone subset_union_left _ F x y).trans short
  obtain ⟨code,rfl⟩ := encodable F hf
  have ok : Fintype.card (Token C) ≤ batch C T * (box G H w C t (code,x,y)).card := by
    rw [box,tokens_size,mul_comm]
    exact (Nat.lt_mul_div_succ _ hT).le.trans (Nat.mul_le_mul_right _ enough)
  obtain ⟨i,hit⟩ := hits good _ ok
  obtain ⟨p,hp,eq⟩ := mem_image.mp hit
  obtain ⟨ne,le⟩ := useful_iff.mp (mem_sigma.mp hp).1
  refine (antitone (insert_subset ?_ subset_union_left) _ _ x y).trans le
  apply mem_union.mpr
  right
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,?_⟩
  rw [← eq,oneLink,ite_eq_right ne]
  exact mem_singleton_self _

local notation "N" => Fintype.card V

theorem randomized_deferred (ht : 0 < t) (hT : 0 < T) (hf : 0 < f) (hn : 0 < N)
    (h : deferred G H w C f t T) :
    ∃ B : Finset (Tape (Token C) (batch C T) (rounds N f)),
      (N+1)^(3*f)*B.card ≤ Fintype.card (Tape (Token C) (batch C T) (rounds N f)) ∧
      (∀ a : Tape (Token C) (batch C T) (rounds N f),
        (augment H a).card ≤ H.card + batch C T * rounds N f) ∧
      (∀ a ∉ B, Emulator G (augment H a) w f t) ∧ ∃ a, a ∉ B := by
  let S := box G H w C t (f := f)
  have hb : 0 < batch C T := Nat.succ_pos _
  exact ⟨bad (batch C T) (rounds N f) S, failure_bound S hb hf (index_card V f),
    augment_size H,fun _ ha => deferred_good ht hT h ha,exists_good S hb hf hn (index_card V f)⟩

end
end VFTEmulators
