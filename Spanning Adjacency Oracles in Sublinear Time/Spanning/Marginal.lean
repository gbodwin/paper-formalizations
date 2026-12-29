import Spanning.Hyper
import Spanning.Centers

namespace Spanning
open Finset
variable {V A : Type} [DecidableEq V] [Fintype V] [DecidableEq A]

omit [DecidableEq A] in
theorem marginal (M : V → Finset A) (v : V) {B : Finset A}
    {q : ℕ} (bound : q * B.card ≤ (M v).card) :
    q * (Fintype.piFinset (Function.update M v B)).card ≤ (Fintype.piFinset M).card := by
  rw [Fintype.card_piFinset,Fintype.card_piFinset,
    ← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun i => (M i).card) (mem_univ v),
    Function.update_self,← mul_assoc]
  apply Nat.mul_le_mul bound
  apply le_of_eq
  apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp hi).1]

variable {G : Graph V}

def nb (G : Graph V) (v : V) := univ.filter fun x => Link G v x

def pool (G : Graph V) (k : ℕ) := Fintype.piFinset fun v => draw (nb G v) k

theorem pool_live (G : Graph V) (k : ℕ) : (pool G k).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ => draw_live .. 

def fiber (G : Graph V) (c : V → V) (v a : V) :=
  (nb G v).filter fun x => c x = a

def missed (G : Graph V) (c : V → V) (k : ℕ) (v a : V) :=
  (pool G k).filter fun w => Disjoint (w v) (fiber G c v a)

theorem pair_miss (c : V → V) (v a : V) {d : ℕ} (pos : 0 < d)
    (live : (fiber G c v a).Nonempty)
    (size : (nb G v).card ≤ d*(fiber G c v a).card) (j : ℕ) :
    2^j * (missed G c (d*j) v a).card ≤ (pool G (d*j)).card := by
  let M := fun u => draw (nb G u) (d*j)
  let B := (M v).filter fun s => Disjoint s (fiber G c v a)
  have sub : B ⊆ M v := filter_subset _ _
  have b := draw_miss (show fiber G c v a ⊆ nb G v from filter_subset _ _) live
    pos ((card_le_card sdiff_subset).trans size) j
  have t := marginal M v b
  rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ sub] at t
  apply le_trans _ t
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w h
  obtain ⟨hw,miss⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hw,mem_filter.mpr ⟨Fintype.mem_piFinset.mp hw v,miss⟩⟩

end Spanning
