import OnlineReachabilityPreservers.OrbitReturn
import OnlineReachabilityPreservers.OrbitPacking

/-! Hold both quota vectors fixed while discarding paths. The chosen
class has both costs at most a two-hundredth of its own mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Orbit
open Finset SharedBins Tangle Raffle Hinge Dapple
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D : ℕ} {rows : Fin p → List (Fin n)} [NeZero D]

theorem thin (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n < mass rows) (long : 8*p < mass rows)
    (v : 800 * vertexCost rows k ≤ D*seeds p n*mass rows)
    (w : 800 * pathCost rows k ≤ D*seeds n p*mass rows) :
    ∃ U ≤ mass rows, mass rows ≤ 2*D*U ∧ Small n p k (mass rows) U := by
  let _ : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  let _ : NeZero p.factorial := ⟨(Nat.factorial_pos p).ne'⟩
  choose l diff appears using fun t : loops rows k => vertex_pair t
  choose r other occurs using fun s : walks rows k => path_pair s
  let j (t : loops rows k) := t.val.2.2 0
  let i (s : walks rows k) := s.val.1.1
  let W (t : loops rows k) := seeds p n / factor (vq rows) (chain rows t)
  let B (s : walks rows k) := seeds n p / factor (pq rows) s.val.2
  obtain ⟨g,b,saved,cheap,bill⟩ := Orbit.pick j l i r W B (D := D) (N := seeds p n)
    (B := seeds n p) (Hinge.lengths rows) Fintype.card_pos Fintype.card_pos diff other v w
  let cut := keep rows g b
  have eq : gain (Hinge.lengths rows) g b = mass cut := by
    apply sum_congr rfl
    intro a _
    by_cases h : g a = b <;> simp [cut,keep,Hinge.lengths,h]
  rw [eq] at saved cheap bill
  rw [← (cells j l g b).sum_coe_sort W] at cheap
  rw [← (cells i r g b).sum_coe_sort B] at bill
  have below := sub g b rows
  have legal : HalfBridgeFree (Before cut) k := by
    intro a len br earlier
    apply free len (br.mapPaths id Function.injective_id
      (fun i _ _ h => listBefore_of_sublist (ss i) (below i) h))
    exact earlier
  have count : (∑ z, degrees rows z) = mass rows := by
    unfold degrees
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (ss i)
  obtain ⟨vr,vf,vu⟩ := room (degrees rows) dense hn count
  obtain ⟨pr,pf,pu⟩ := room (Hinge.lengths rows) long hp rfl
  have vp z : 0 < vq rows z := Nat.add_pos_left (by decide) _
  have pp a : 0 < pq rows a := Nat.add_pos_left (by decide) _
  have under (z) : degrees cut z ≤ degrees rows z := by
    apply card_le_card
    intro i hi
    simp only [mem_occurrences,List.mem_toFinset] at hi ⊢
    exact (below i).subset hi
  refine ⟨mass cut,sum_le_sum (fun i _ => (below i).length_le),saved,?_⟩
  exact Orbit.packing (fun a => (below a).nodup (ss a)) legal hn hp dense long rfl vr pr
    (fun z => (under z).trans (vf z)) (fun a => (below a).length_le.trans (pf a))
    (balanced vp (fun z => Nat.dvd_factorial (vp z) (vu z)))
    (balanced pp (fun a => Nat.dvd_factorial (pp a) (pu a)))
    (refine_dvd vp) (refine_dvd pp)
    (fun t : cells j l g b => forest _ _ (mem_filter.mp t.val.property).2.1)
    (fun s : cells i r g b => (mem_filter.mp s.val.property).2.2.2.1)
    (on_vertices ss g b l appears) (Dapple.restrict g b ss (on_paths r occurs)) cheap bill

end OnlineReachabilityPreservers.Orbit
