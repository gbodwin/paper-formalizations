import OccGuarantee
import DPTimeRational

namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform
variable {V : Type} {n : ℕ} [Fintype V] [Nonempty V]
variable (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)

def setup (b : Bool) (η : ℚ) : Config V n :=
  ⟨e,q,U,A,(padding η (Fintype.card V)).1,b⟩

/-- Zero-step and zero-weight cases give one part. If the requested
depth reaches the number of vertices, return singleton parts. -/
def generate (b : Bool) (η : ℚ) (k : ℕ) : Result V :=
  if 0 < k ∧ 0 < η then
    if k < Fintype.card V then
      let c := setup e q U A b η
      charge (finish c (Occ.run c k)) 5
    else charge (identityGraph e A) 3
  else charge (empty V) 2

def depth (b : Bool) (ε : ℚ) (s : ℕ) :=
  let z := ⌊1/ε^2⌋₊
  if b then (min s z - 4) / 5 else min s (z / 2)

/-- Only s (the height for the strong promise), never its tower, is supplied. -/
def solve (b : Bool) (a C ε : ℚ) (s : ℕ) :=
  let w := RefineRun.tolerance A a C ε
  charge (generate e q U A b w.1 (depth b ε s)) (w.2+6)

theorem depth_eq (ε : ℚ) (s : ℕ) :
    depth false ε s = Calibration.weakSteps ε s ∧
    depth true ε s = Calibration.strongSteps ε s := by
  have h : ⌊1/(ε:ℝ)^2⌋₊ = ⌊1/ε^2⌋₊ := by
    have eq : ((1/ε^2:ℚ):ℝ) = 1/(ε:ℝ)^2 := by rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow]
    rw [← eq]
    exact DPTime.floor_transfer _
  rw [Calibration.weakSteps,Calibration.strongSteps,h]
  exact ⟨rfl,rfl⟩

variable {A q} {G : Graph V} {Q : Mat V → Cut V} {K B : ℝ} {η : ℚ} {k : ℕ}

theorem valid (hg : RefineRun.lift A = G.adj) (impl : ∀ D, q D = Q (RefineRun.lift D))
    (b : Bool) (h : 0 < η) :
    Correct (setup e q U A b η) G Q := ⟨hg,padding_pos h,impl⟩

theorem padding_ok (b : Bool) (η : ℚ) :
    (Fintype.card V:ℝ) * (setup e q U A b η).α ≤ (η:ℝ) := by
  unfold setup
  dsimp only
  rw [padding_eq,pad_total]

theorem weak_generate (hg : RefineRun.lift A = G.adj) (impl : ∀ D, q D = Q (RefineRun.lift D))
    (he : 0 < η) (hk : 0 < k) (pr : ∃ d, Pseudo G.adj d k B)
    (cal : B ≤ Real.sqrt k * η) (hK : 0 ≤ K) (oracle : Oracle.Guarantee Q K) :
    let Y := generate e q U A false η k
    Y.partition.k ≤ 4^k ∧ Weak G Y (K*(17*η)) := by
  dsimp only [generate]
  rw [ite_eq_left (And.intro hk he)]
  split
  · exact weak_run (valid e U hg impl false he) rfl (padding_ok e U _ _) hk pr cal hK oracle
  · rename_i big
    obtain ⟨H,enc,eq⟩ := identity_ok hg e
    have size : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
    refine ⟨(size.symm.trans_le (le_of_not_gt big)).trans
      (Nat.lt_pow_self (by decide : 1 < 4)).le,H,enc,fun C => ?_⟩
    rw [eq,rect_sub,sub_self,abs_zero]
    positivity

theorem strong_generate (hg : RefineRun.lift A = G.adj) (impl : ∀ D, q D = Q (RefineRun.lift D))
    (he : 0 < η) (hk : 0 < k) (pr : ∃ d, Pseudo G.adj d (roundsNeeded k) B)
    (cal : B ≤ Real.sqrt k * η) (hK : 0 ≤ K) (oracle : Oracle.Guarantee Q K) :
    let Y := generate e q U A true η k
    Y.partition.k ≤ tw (5*k) ∧ Strong G Y (K*(11*η)) := by
  dsimp only [generate]
  rw [ite_eq_left (And.intro hk he)]
  split
  · exact strong_run (valid e U hg impl true he) rfl (Rat.cast_pos.mpr he)
      (padding_ok e U _ _) hk pr cal hK oracle
  · rename_i big
    obtain ⟨H,enc,eq⟩ := identity_ok hg e
    have size : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
    refine ⟨(size.symm.trans_le (le_of_not_gt big)).trans
      ((show k ≤ 5*k by omega).trans (tw_mono.id_le _)),H,enc,fun C _ => ?_⟩
    rw [eq]
    simp [tests,rect]
    positivity
end GraphRegularity.Occ
