import OnlineReachabilityPreservers.ZoneJuniperRectangle

/-! Sum a failed peeling test over one vertex coloring. The degree charge is paid only once, even for the rows that occur in every color. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HundredMean
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
  {rows : Fin p → List V} {A : Finset V}

variable {r : ℕ}

theorem Frame.group (h : Frame rows A n M k) (fail : ¬Result n p k M)
    (f : V → Fin r) (B : Finset (Fin p)) (Y : Fin p → Finset V)
    (part : ∀ i, Y i ⊆ marks rows A i)
    (width : ∀ i b, SharedBins.load (Y i) f b ≤ 4*M/p) :
    4*p*(∑ i ∈ B, (Y i).card) ≤ p*M + r*M*B.card := by
  let C (b) := A.filter fun v => f v = b
  let Z (b) (i) := (Y i).filter fun v => f v = b
  have inside (b i) : Z b i ⊆ marks rows (C b) i := by
    intro v m
    obtain ⟨on,hue⟩ := mem_filter.mp m
    obtain ⟨hit,a⟩ := mem_inter.mp (part i on)
    exact mem_inter.mpr ⟨hit,mem_filter.mpr ⟨a,hue⟩⟩
  have pay := sum_le_sum (s:=univ) fun b _ =>
    h.fee fail (C b) B (filter_subset ..) (Z b) (inside b) (fun i => width i b)
  have count : (∑ b, (C b).card) = A.card := SharedBins.total A f
  have mass : (∑ b, ∑ i ∈ B, (Z b i).card) = ∑ i ∈ B, (Y i).card := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => SharedBins.total (Y i) f
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass,count,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at pay
  apply Nat.le_of_mul_le_mul_left _ h.hn
  have fit := Nat.mul_le_mul_left (p*M) h.fit
  nlinarith only [fit,pay]

theorem Frame.plain (h : Frame rows A n M k) (fail : ¬Result n p k M) :
    4*p*(∑ i, min (4*M/p) (marks rows A i).card) ≤ 2*(p*M) := by
  choose Y sub eq using fun i => exists_subset_card_eq
    (s := marks rows A i) (min_le_right (4*M/p) _)
  have width (i) (b : Fin 1) : SharedBins.load (Y i) (fun _ => 0) b ≤ 4*M/p :=
    (card_filter_le ..).trans ((eq i).trans_le (min_le_left ..))
  have pay := h.group fail (fun _ => (0 : Fin 1)) univ Y sub width
  simp only [eq,card_univ,Fintype.card_fin,one_mul] at pay
  rw [Nat.mul_comm M p] at pay
  omega

theorem Frame.colored (h : Frame rows A n M k) (fail : ¬Result n p k M)
    (B : Finset (Fin p)) (pos : 0 < r) :
    36*p*(∑ i ∈ B, min (r*(4*M/p)) (marks rows A i).card) ≤
      10*(p*M) + 10*r*M*B.card := by
  have large : 30 ≤ 4*M/p := (Nat.le_div_iff_mul_le h.hp).mpr (by have := h.long; omega)
  obtain ⟨f,Y,sub,off,width,pay⟩ := SharedBins.quota (marks rows A) B pos large
  have same : (∑ i ∈ B, (Y i).card) = ∑ i, (Y i).card :=
    sum_subset (subset_univ B) fun i _ away => by rw [off i away,card_empty]
  have size := h.group fail f B Y sub width
  rw [same] at size
  unfold SharedBins.score at pay
  nlinarith only [Nat.mul_le_mul_left (4*p) pay,size]

end OnlineReachabilityPreservers.HundredMean
