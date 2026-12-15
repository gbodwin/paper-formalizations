import OnlineReachabilityPreservers.ZoneIrisRow
import OnlineReachabilityPreservers.RowBandCrossing

/-! Keep equal positive lengths at the selected width and preserve half exclusion through eight. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open SevenRanks (cells level choose_width below Avoid flatCost)
open RowBand Comparison
open scoped Sigma.Lex



theorem Core.flat (h : Core rows kept) (hp : 0 < p) (long : p ≤ mass kept)
    {T : ℕ} (ht : 0 < T) (size : ∀ i, (kept i).length/(mass kept/p) < 2^(T*T)) :
    Flat n p 8 (mass kept) (flatCost T) := by
  let M := mass kept
  obtain ⟨W,wide,m,c,cover,cost,all⟩ := choose_width (cells rows kept)
    (level rows kept (Arc rows)) (level rows kept (Early rows))
    (below rows kept (Arc rows)) (below rows kept (Early rows)) hp long (sum_congr rfl fun i _ => h.count i) ht
    (fun i => by rw [h.count];exact size i)
  choose q bound parts inside disj width retained under arc early using fun i => h.localPack (all i)
  let J := Σₗ i : Fin p, Fin (q i)
  let parent (j : J) := j.fst
  let pieces (j : J) := parts j.fst j.snd
  have sub (j : J) : (pieces j).Sublist (kept (parent j)) := inside _ _
  have nd i := (h.sub i).nodup (h.simple i)
  have mono : Monotone parent := by
    rintro ⟨i,a⟩ ⟨j,b⟩ w
    rcases Sigma.Lex.le_def.mp w with lt | ⟨eq,_⟩
    · exact lt.le
    exact eq.le
  have avoid {F : SevenRanks.Test n p} (test : ∀ i, Avoid rows (parts i) (fun _ => i) F) :
      Avoid rows pieces parent F := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne eq
    change i = j at eq
    subst j
    exact @test i a b (fun e => ne (by subst b; rfl)) rfl
  have legal : HalfBridgeFree (Before pieces) 8 := by
    refine h.split mono
      (fun {j _ _} step => listBefore_of_sublist (paths := fun j => kept (parent j))
        (cut := pieces) (nd _) (sub j) step) ?_ (avoid arc) (avoid early)
    rintro ⟨i,a⟩ ⟨j,b⟩ x ne eq
    change i = j at eq
    subst j
    exact @disj i a b x (fun e => ne (by subst b; rfl))
  have total : (∑ j, (pieces j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Fin (q i))) (fun j => (pieces j).length)
      (fun j => (parts j.fst j.snd).length) (fun _ => rfl),Fintype.sum_sigma]
  have keep := sum_le_sum (s := univ) fun i _ => retained i
  rw [← mul_sum,← total] at keep
  have room : Fintype.card J * W ≤ 64200 * ∑ j, (pieces j).length := by
    simp only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul]
    have slots := sum_le_sum (s := univ) fun i _ => bound i
    rw [sum_add_distrib,← mul_sum] at slots
    exact slots.trans ((Nat.add_le_add cost le_rfl).trans ((show 640*(∑ i, m i) + 2*(∑ i, m i) =
      642*(∑ i, m i) by ring).le.trans ((Nat.mul_le_mul_left 642 keep).trans_eq (by ring))))
  have upper : (∑ j, (pieces j).length) ≤ M :=
    total.trans_le (sum_le_sum fun i _ => under i)
  have pw := (Nat.div_pos long hp).trans_le wide
  have supply : M ≤ 2*(p*W) := by
    have := Nat.mod_add_div M p
    have := Nat.mod_lt M hp
    have fit : p*(M/p) ≤ p*W := Nat.mul_le_mul_left p wide
    have := Nat.le_mul_of_pos_right p pw
    omega
  obtain ⟨k,fit,e,d,pd,big,paid⟩ := capacity_sample (p := p) (fun j => (pieces j).length)
    pw (by decide : 0 < 64200) room (fun j => width j.fst j.snd) (upper.trans supply)
  have lower : M ≤ flatCost T * (k*d) := by
    unfold flatCost
    rw [mul_assoc (320*T*100),mul_assoc (320*T)]
    exact cover.trans (Nat.mul_le_mul_left _ (keep.trans (Nat.mul_le_mul_left _ paid)))
  have pk := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left ((hp.trans_le long).trans_le lower))
  have allowed : HalfBridgeFree (Before (fun i => pieces (e i))) 8 := by
    intro j le b first
    exact legal le (b.mapPaths e e.injective (fun _ _ _ step => step)) (e.strictMono first)
  exact ⟨n,le_rfl,k,fit,d,pk,pd,lower,shorten (fun i => (sub (e i)).nodup (nd _)) allowed big⟩

end OnlineReachabilityPreservers.EightRanks
