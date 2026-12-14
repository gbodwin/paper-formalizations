import OnlineReachabilityPreservers.ZFixedPacking
import OnlineReachabilityPreservers.RowBandCrossing

/-! A degree test on just the selected positions, using their own
support. It is inherited by a sample in which a parent contributes
at most one occurrence of each vertex across all its pieces. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p q k d M C W : ℕ} {S : Fin p → Finset (Fin n)} {paths : Family n q}

def Spread (S : Fin p → Finset (Fin n)) (M d : ℕ) : Prop :=
  ∀ x, (univ.biUnion S).card * (occurrences S x).card ≤ d*M

theorem inherit_spread (spread : Spread S M d) (parent : Fin q → Fin p)
    (on : ∀ i x, x ∈ paths i → x ∈ S (parent i))
    (apart : ∀ ⦃i j x⦄, parent i = parent j → x ∈ paths i → x ∈ paths j → i = j) (x : Fin n) :
    ((pieceIncidences paths univ).image Prod.snd).card *
      (occurrences (fun i => (paths i).toFinset) x).card ≤ d*M := by
  apply le_trans _ (spread x)
  apply Nat.mul_le_mul
  · apply card_le_card
    intro y hy
    obtain ⟨⟨i,z⟩,m,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨parent i,mem_univ _,on i z (mem_pieceIncidences.mp m).2⟩
  apply card_le_card_of_injOn parent
  all_goals have get {i : Fin q} (m : i ∈ occurrences (fun i => (paths i).toFinset) x) : x ∈ paths i := by simpa [mem_occurrences] using m
  · intro i m
    exact mem_occurrences.mpr (on i x (get m))
  intro i mi j mj eq
  exact apart (x := x) eq (get mi)
    (get mj)

def band (d C : ℕ) := 16*((d+1)*C)
def charge (d C : ℕ) := C * (25600 * (1024*(Nat.log 2 (band d C)+1)))

theorem regular (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) k)
    (fit : q ≤ p) (pm : 0 < M) (share : M ≤ C * mass paths)
    (short : ∀ i, (paths i).length ≤ W) (room : p*W ≤ M)
    (deg : ∀ x, ((pieceIncidences paths univ).image Prod.snd).card *
      (occurrences (fun i => (paths i).toFinset) x).card ≤ d*M) :
    Clean n p k M (charge d C) := by
  let A := pieceIncidences paths univ
  have count : A.card = mass paths := pieceIncidences_card ss univ
  have upper : mass paths ≤ M := by
    have le := sum_le_sum (s := univ) (fun i _ => short i)
    simpa [mass] using le.trans (by simp; exact (Nat.mul_le_mul_right W fit).trans room :
      (∑ _i : Fin q, W) ≤ M)
  have pos := Nat.pos_of_mul_pos_left (pm.trans_le share)
  have hit : A.Nonempty := card_pos.mp (count.symm ▸ pos)
  have pay {x : ℕ} (h : x ≤ (d+1)*M) : 16*x ≤ band d C*A.card := by
    rw [band,count,mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ share))
  have left : BandLimit A Prod.fst (band d C) := by
    right
    intro i
    rw [projectionFiberCard_row,List.toFinset_card_of_nodup (ss i)]
    have few : (A.image Prod.fst).card ≤ q := by simpa using card_le_univ (A.image Prod.fst)
    exact pay (((Nat.mul_le_mul (few.trans fit) (short i)).trans room).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have right : BandLimit A Prod.snd (band d C) := by
    right
    intro x
    rw [projectionFiberCard_vertex]
    exact pay ((deg x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  obtain ⟨V,sub,active,rr,rg,dr,dg⟩ :=
    exists_band_density_block Prod.fst Prod.snd hit left right
  let F := 1024*(Nat.log 2 (band d C)+1)
  have transfer {a : ℕ} {f : Fin q × Fin n → Fin a} (h : BandDensity (band d C) A V f) :
      (∑ i, (paths i).length) * (V.image f).card ≤ F*V.card*a := by
    change mass paths * _ ≤ _
    rw [← count]
    exact h.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (A.image f)))
  obtain ⟨w,hw,u,hu,clean,simple,legal,lower,cap,caps⟩ :=
    regularization_list_output_average_of_density_block (k := k) true paths ss free pos V sub
      active rr rg (by unfold F; positivity : 0 < F) (transfer dr) (transfer dg)
  refine ⟨w,hw,u,hu.trans fit,clean,simple,legal,?_,cap.trans upper,caps⟩
  rw [charge,mul_assoc]
  exact share.trans (Nat.mul_le_mul_left _ lower)

end OnlineReachabilityPreservers.FixedReturn
