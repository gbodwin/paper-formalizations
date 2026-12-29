prelude
import Encode37
namespace Twin
open JointCover Host Fabric Flow36

variable {A V E : Type} [DecidableEq A] [DecidableEq E] [DecidableEq V]
  {g : A → V × V} {phys : E → V × V} {xs : List A} {G : List E}
  {D : A → Nat} {P : Twin.Plan A E} {L c K : Nat}

def volumes (P : Twin.Plan A E) (k : Key A) := mass (P k) Prod.fst
def encode (g : A → V × V) (phys : E → V × V) (L : Nat) (P : Twin.Plan A E) (k : Key A) :=
  records phys (endpoint g k).2 L (P k)

theorem recordExact (nd : xs.Nodup) (hl : 0 < L) (legal : Legal g phys xs G L P) :
    let T := encode g phys L P
    (∀ k : Key A, k.1 ∈ xs → Directed phys G (endpoint g k).1 (endpoint g k).2
      L (volumes P k) (T k)) ∧
    ∀ u ∈ arcs xs G, meter xs (volumes P) T u = raw xs P u := by
  have h (k : Key A) (hk : k.1 ∈ xs) := tally hl (legal k hk)
  refine ⟨fun k hk => (h k hk).1,?_⟩
  rintro (k|b) hu
  · exact (stub_use nd (stub_mem.mp hu) P).symm
  · rw [meter,road_use,traffic,paired,paired]
    unfold encode
    exact list_congr fun a ha => by simp only [(h (a,false) ha).2 b,(h (a,true) ha).2 b]

omit [DecidableEq V] in
theorem indicator (simpP : Simple g phys xs P) {k : Key A} (hk : k.1 ∈ xs)
    {z : Nat × Word E} (hz : z ∈ P k) (u : Label A E) :
    mass (column k z.2) (hit u) = if u ∈ column k z.2 then 1 else 0 := by
  have nd : (column k z.2).Nodup := by
    rw [column,List.nodup_cons]
    refine ⟨by simp,?_⟩
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (Sum.inr.inj e)) (distinct (simpP k hk z hz))
  split
  next hu =>
    apply Nat.le_antisymm (oneHit nd _)
    simpa [hit] using summand hu (hit u)
  next hu => exact no_hit hu

/-- A single feasible scaled path-family objective is sufficient for all
counter comparisons, even if the maximizing scale chosen later differs. -/
theorem pathPromise (nd : xs.Nodup) (hl : 0 < L) (legal : Legal g phys xs G L P)
    {r : Rate} (fit : Feasible xs G D c P r)
    (gain : ∀ (Q : Twin.Plan A E) (d : Nat), Legal g phys xs G L Q → Simple g phys xs Q →
      Feasible xs G D c Q ⟨1,d⟩ →
      (K-1)*score xs Q*r.den ≤ K*score xs P*d*r.num) :
    Approx g phys xs G D L c K (volumes P) (encode g phys L P) := by
  refine scalar_iff.mpr ⟨r,fit.1,?_,gain⟩
  intro u hu
  rw [fits,(recordExact nd hl legal).2 u hu]
  exact fit.2 u hu
end Twin
