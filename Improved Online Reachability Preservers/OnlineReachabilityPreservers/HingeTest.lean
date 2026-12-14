import OnlineReachabilityPreservers.HingeQuotas
import OnlineReachabilityPreservers.TangleBudget

/-! A two-sided test at the original averages that requires no choice
of the quotas, colorings or order of the output paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle SharedBins
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} (rows : Fin p → List (Fin n))

def degrees (v : Fin n) := (occurrences (fun i => (rows i).toFinset) v).card
def lengths (i : Fin p) := (rows i).length
def vq := quotas (degrees rows) (mass rows)
def pq := quotas (lengths rows) (mass rows)

def Vertices (k : ℕ) :=
  ∃ (T : Type) (_ : Fintype T) (F : T → List (Step (Fin n) (Fin p)))
      (j : T → Fin n) (x : T → Fin p),
    (∀ t, Forest (F t)) ∧ Cover rows k (fun v w => vq rows v ∣ vq rows w) F j x ∧
    200 * cost F (vq rows) (seeds p n) ≤ seeds p n * mass rows

def Paths (k : ℕ) :=
  ∃ (S : Type) (_ : Fintype S) (G : S → List (Step (Fin p) (Fin n)))
      (l : S → Fin p) (y : S → Fin n),
    (∀ s, Forest (G s)) ∧ Tangle.Cover rows k (fun i j => pq rows i ∣ pq rows j) G l y ∧
    200 * cost G (pq rows) (seeds n p) ≤ seeds n p * mass rows

theorem test (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n < mass rows) (long : 8*p < mass rows)
    (vertex : Vertices rows k) (path : Paths rows k) : Result n p k (mass rows) := by
  have count : (∑ v, degrees rows v) = mass rows := by
    unfold degrees
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (ss i)
  obtain ⟨vr,vf,vu⟩ := room (degrees rows) dense hn count
  obtain ⟨pr,pf,pu⟩ := room (lengths rows) long hp rfl
  have vp v : 0 < vq rows v := Nat.add_pos_left (by decide) _
  have pp i : 0 < pq rows i := Nat.add_pos_left (by decide) _
  obtain ⟨T,ft,F,j,x,trees,plan,cheap⟩ := vertex
  obtain ⟨S,fs,G,l,y,woods,other,bill⟩ := path
  let _ : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  let _ : NeZero p.factorial := ⟨(Nat.factorial_pos p).ne'⟩
  exact packing ss free hn hp dense long rfl vr pr vf pf
    (balanced vp (fun v => Nat.dvd_factorial (vp v) (vu v)))
    (balanced pp (fun i => Nat.dvd_factorial (pp i) (pu i)))
    (refine_dvd vp) (refine_dvd pp) trees woods plan other cheap bill

end OnlineReachabilityPreservers.Hinge
