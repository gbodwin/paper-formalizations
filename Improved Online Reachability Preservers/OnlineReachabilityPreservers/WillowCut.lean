import OnlineReachabilityPreservers.WillowView

/-! A single cut before any exclusions. Its two sides support different types of return. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

variable {h m : ℕ} {K : Type} {key : Fin m → Cell n p → K}
  {S : Finset (Cell n p)} {v : Cell n p}

theorem allowed {L : Type} [Fintype L] {f : L → Cell n p → K} {B : L → Finset K}
    {u : Cell n p} : u ∈ allow f S v B ↔ u ∈ S ∧ ∀ l, f l u = f l v ∨ f l u ∉ B l :=
  mem_filter

def Spread (src rows : Family n p) (W : ℕ) (v : Cell n p) (t : ℕ) :=
  (∃ a, Start rows v.1 v.2 a true) ∧ (∃ d, Link rows v.1 v.2 d false) ∧
  (∃ x, Link rows v.1 v.2 x true ∧ block src W v.1 x < t) ∧
  ∃ y, Start rows v.1 v.2 y false ∧ t ≤ block src W v.1 y

def Stable (src : Family n p) (W h : ℕ) (key : Fin m → Cell n p → K)
    (S : Finset (Cell n p)) (v : Cell n p) :=
  ∃ t, ∀ D : Fin m → Finset K, (∀ l, (D l).card ≤ h) →
    Spread src (view src (allow key S v D)) W v t

theorem Spread.fork {t} (w : Spread src rows W v t) : Fork src rows W v.1 v.2 := by
  obtain ⟨a,b,⟨x,lo,l⟩,y,hi,g⟩ := w
  exact ⟨a,b,x,y,lo,hi,l.trans_le g⟩

theorem threshold (nd : ∀ i, (src i).Nodup)
    (rich : ∀ D : Fin m → Finset K, (∀ l, (D l).card ≤ 2*h) →
      Fork src (view src (allow key S v D)) W v.1 v.2) :
    Stable src W h key S v := by
  let R (D) := view src (allow key S v D)
  let low (t : ℕ) := ∀ D : Fin m → Finset K, (∀ l, (D l).card ≤ h) →
    ∃ x, Link (R D) v.1 v.2 x true ∧ block src W v.1 x < t
  have ex : ∃ t, low t := by
    refine ⟨(src v.1).length/W+1,fun D hd => ?_⟩
    obtain ⟨_,_,x,_,l,_,_⟩ := rich D fun j => (hd j).trans (by omega)
    exact ⟨x,l,Nat.lt_succ_of_le (Nat.div_le_div_right List.idxOf_le_length)⟩
  let t := Nat.find ex
  have ok : low t := Nat.find_spec ex
  have pos : t ≠ 0 := by
    obtain ⟨_,_,lt⟩ := ok (fun _ => ∅) (by simp)
    omega
  have miss : ¬ low (t-1) := Nat.find_min ex (show t-1 < t by omega)
  unfold low at miss
  push Not at miss
  obtain ⟨B,hb,absent⟩ := miss
  refine ⟨t,fun D hd => ?_⟩
  let U := fun l => D l ∪ B l
  have span : ∀ l, (U l).card ≤ 2*h := fun l =>
    (card_union_le ..).trans ((Nat.add_le_add (hd l) (hb l)).trans_eq (two_mul h).symm)
  obtain ⟨⟨a,arc⟩,⟨d,inc⟩,x,y,out,early,apart⟩ := rich U span
  have sub (E : Fin m → Finset K) (e : ∀ l, E l ⊆ U l) :
      allow key S v U ⊆ allow key S v E := by
    intro u hit
    obtain ⟨on,clear⟩ := allowed.mp hit
    exact allowed.mpr ⟨on,fun l => (clear l).imp_right (fun h bad => h (e l bad))⟩
  have keep := sub D (fun _ => subset_union_left)
  have left := absent x (out.mono nd (sub B fun _ => subset_union_right))
  exact ⟨⟨a,arc.mono nd keep⟩,⟨d,inc.mono nd keep⟩,ok D hd,y,early.mono nd keep,by omega⟩

theorem blocked (nd : ∀ i, (src i).Nodup) (miss : ¬ Stable src W h key S v) :
    ∃ D : Fin m → Finset K, (∀ l, (D l).card ≤ 2*h) ∧
      ¬ Fork src (view src (allow key S v D)) W v.1 v.2 := by
  by_contra! all
  exact miss (threshold nd all)

end OnlineReachabilityPreservers.Willow
