import Amplification.Edges
import Mathlib.Algebra.Group.Fin.Basic
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section

lemma adjacent_requires {V : Type*} {G : SimpleGraph V} {u v : V} (e : G.Adj u v) :
    Requires G u v s(u,v) := by
  refine ⟨e.reachable,?_⟩
  intro w hw
  rw [dist_eq_one_iff_adj.mpr e] at hw
  cases w with
  | nil => simp at hw
  | cons e p =>
    simp only [Walk.length_cons,Nat.succ.injEq] at hw
    have eq := p.eq_of_length_eq_zero hw
    rw [Walk.edges_cons]
    exact List.mem_cons.mpr (.inl (by rw [eq]))

def terminals {V : Type*} (P : Finset (V × V)) := P.image Prod.fst ∪ P.image Prod.snd

lemma Blocks.pair_card {V : Type*} {G : SimpleGraph V} {T : Finset V} {J R B : Type}
    [Fintype J] [Fintype R] (D : Blocks G T J R B) {k : ℕ} (hk : 0 < k)
    (hinj : Function.Injective (D.demand hk)) : (D.pairs hk).card = Fintype.card J * Fintype.card R^k := by
  rw [Blocks.pairs,card_image_of_injective _ hinj]
  simp [Token]

namespace Clique
open Product
abbrev Side (t : ℕ) := Fin t × Fin 2
def base (t : ℕ) : SimpleGraph (Side t) where
  Adj u v := u.2 ≠ v.2
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def family (t : ℕ) : Blocks (base t) univ (Fin t) (Fin t) Unit where
  src _ r := ⟨(r,0),mem_univ _⟩
  dst j r := ⟨(j+r,1),mem_univ _⟩
  left _ _ _ h := congrArg (fun x => x.val.1) h
  right _ _ _ h := add_left_cancel (congrArg (fun x => x.val.1) h)
  edge := ⟨fun p => s((p.2.1,0),(p.1+p.2.1,1)), by
    rintro ⟨j,r,⟨⟩⟩ ⟨j',r',⟨⟩⟩ he
    rcases Sym2.eq_iff.mp he with ⟨h,g⟩|⟨h,_⟩
    · have hr : r = r' := congrArg Prod.fst h
      subst r'
      have hj : j = j' := add_right_cancel (congrArg Prod.fst g)
      subst j'; rfl
    · exact (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.snd h) |>.elim⟩
  forced _ _ _ := adjacent_requires (show (0 : Fin 2) ≠ 1 by decide)

variable {k : ℕ}

lemma count (t : ℕ) (hk : 0 < k) : ((family t).pairs hk).card = t^(k+1) := by
  have inj : Function.Injective ((family t).demand hk) := by
    rintro ⟨j,r⟩ ⟨j',r'⟩ he
    have hu := ports_inj _ (congrArg Prod.fst he)
    have hv := ports_inj _ (congrArg Prod.snd he)
    have hr : r = r' := funext fun i => congrArg (fun x => x.val.1) (congrFun hu i)
    subst r'
    have hj : j = j' := add_right_cancel (b := r ⟨0,hk⟩)
      (congrArg (fun x => x.val.1) (congrFun hv ⟨0,hk⟩))
    subst j'; rfl
  rw [Blocks.pair_card _ _ inj]
  simp [pow_succ']

theorem lower (t : ℕ) (hk : 0 < k) (H : SimpleGraph (Node (univ : Finset (Side t)) k))
    (h : Spans (graph (base t) univ k) H ((family t).pairs hk) (2*k-1)) :
    t^(k+1) ≤ H.edgeFinset.card := by
  have hc : TwoColor (base t) := ⟨Prod.snd,fun _ _ e => e⟩
  simpa only [Fintype.card_fin,Fintype.card_unit,mul_one,pow_succ'] using
    (family t).amplify hk hc H h
end Clique
end
end Amplification
