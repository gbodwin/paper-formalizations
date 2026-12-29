import Directed.MakeLevels
namespace Directed.Maker
open Fair Adaptive Finset
variable {V : Type} [LinearOrder V] {P : Finset (Pair V)}

def rank (P : Finset (Pair V)) (j : ↥P) : List V := [j.val.1,j.val.2]
@[instance_reducible] def ord (P : Finset (Pair V)) : LinearOrder ↥P := LinearOrder.lift' (rank P) (by
    intro x y e
    simp only [rank,List.cons.injEq,and_true] at e
    exact Subtype.ext (Prod.ext e.1 e.2))
def arrange {X : Type} [LinearOrder X] (s : Finset X) := s.sort (· ≤ ·)
def ordered (P : Finset (Pair V)) : List ↥P := @arrange _ (ord P) P.attach
theorem arrangement {X : Type} [LinearOrder X] [DecidableEq X] (s : Finset X) :
    (arrange s).Nodup ∧ (arrange s).toFinset = s ∧ (arrange s).length = s.card := by
  refine ⟨sort_nodup _ _,?_,length_sort ..⟩
  ext x; simp [arrange]

theorem sorted (P : Finset (Pair V)) :
    (ordered P).Nodup ∧ (ordered P).toFinset = P.attach ∧ (ordered P).length = P.card := by
  simpa only [ordered,card_attach] using @arrangement _ (ord P) (inferInstanceAs (DecidableEq ↥P)) P.attach

def demand (P : Finset (Pair V)) (h : P.Nonempty) : Code ↥P :=
  let l := ordered P
  let i := l.head (by
    intro e
    have he : l.length = P.card := (sorted P).2.2
    rw [e,List.length_nil] at he
    exact (card_pos.mpr h).ne he)
  (build (fun _ => 1) i l).2

theorem ones {X : Type} (x : X) (l : List X) :
    (build (fun _ => 1) x l).1 = (l.length:ℚ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [build,ih,List.length_cons,Nat.cast_add,Nat.cast_one]; ring

theorem demand_spec (h : P.Nonempty) :
    (demand P h).ok ∧ (demand P h).depth ≤ P.card ∧
      ∀ f, (P.card:ℝ)*(demand P h).val f = ∑ j : ↥P, f j := by
  unfold demand
  dsimp only
  generalize (ordered P).head _ = x
  obtain ⟨hn,he,hl⟩ := sorted P
  obtain ⟨_,hc,hd,hv⟩ := build_spec (fun _ => 1) x (fun _ => zero_le_one) (ordered P)
  refine ⟨hc,hd.trans_eq hl,fun f => ?_⟩
  have e := hv f
  rw [ones,hl,Rat.cast_natCast,← List.sum_toFinset _ hn,he] at e
  simpa only [Rat.cast_one,one_mul,univ_eq_attach] using e
end Directed.Maker
