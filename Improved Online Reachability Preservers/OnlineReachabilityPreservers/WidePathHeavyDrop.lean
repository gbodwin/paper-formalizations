import OnlineReachabilityPreservers.WidePathHeavyPair

/-! On an unsuccessful rectangle use the heavy paths of a violating
maximizer, paying for the extra vertices by restriction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k v t M : ℕ}

def Box (n p k : ℕ) : Prop :=
  ∀ v t : ℕ, 257*n ≤ 256*v → 32*v ≤ 33*n → p ≤ t → t ≤ 4*p → At v t k

theorem reserve (fit : 2^20*p ≤ n^2) (low : 257*n ≤ 256*v)
    (high : t ≤ 4*p) : 4*t ≤ (v-n)^2 := by
  have cap := Nat.pow_le_pow_left (show n ≤ 256*(v-n) by omega) 2
  rw [mul_pow] at cap
  norm_num at cap
  omega

theorem drop (four : 4 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (fit : 2^20*p ≤ n^2) (rows : Rows n p) (ok : Valid k rows)
    (large : 160*p ≤ mass rows) (bad : ¬ Box n p k) :
    ∃ a < p, 0 < a ∧ ∃ part : Rows n a, Valid k part ∧
      mass rows ^ 7*a^2 < mass part ^ 7*p^2 := by
  unfold Box at bad
  push Not at bad
  obtain ⟨v,t,low,upper,left,right,fail⟩ := bad
  unfold At at fail
  obtain ⟨literal,miss⟩ := not_forall.mp fail
  obtain ⟨best,valid,dist,top,dense,long,compare⟩ :=
    maximum four (by omega : 0<v) (hp.trans_le left) rows ok (by omega) left
      (reserve fit low right) literal
  have loss : 7*mass best < 15*listLengthExcess best (4*mass best/t) := by
    by_contra! small
    exact miss ⟨best,valid,dist,top,of_clip four (by omega) (by omega) literal best valid dist
      dense long small⟩
  obtain ⟨S,pos,_,_,gain⟩ := Wide.gain best (hp.trans_le left)
    (show (∑ i, (best i).length) = mass best from rfl) (by omega) loss
  let e := S.orderEmbOfFin rfl
  let part := best ∘ e
  have sub : BridgeFree (Before part) k := fun _ h =>
    ⟨fun b => (valid.2 h).false (b.mapPaths e e.injective (fun _ _ _ u => u))⟩
  have eq : (∑ i ∈ S, (best i).length) = ∑ i, (part i).length := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  have small : (∑ i ∈ S, (best i).length) ≤ mass best :=
    sum_le_sum_of_subset (subset_univ S)
  rw [eq] at gain small
  have cut : S.card < p := by
    have h := Wide.transfer right gain (show 32*(∑ i, (part i).length) ≤ 33*mass best by omega)
    exact lt_of_not_ge fun le => h.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
  obtain ⟨out,nd,free,keep⟩ := Wide.restrict_vertices upper part (fun i => valid.1 _) sub
  exact ⟨S.card,cut,pos,out,⟨nd,free⟩,lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left compare 7)) (Wide.transfer right gain keep)⟩

end OnlineReachabilityPreservers.Above
