import OnlineReachabilityPreservers.CrossingVolume
import OnlineReachabilityPreservers.SpanChoice

/-! Count *all* positions on the input paths from which a short
rainbow route avoiding that path can reach one of its earlier blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset Detour OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W r : ℕ} {src : Fin p → List (Fin n)}

open scoped Classical in
noncomputable def starts (src : Fin p → List (Fin n)) (W r : ℕ) (i : Fin p) :=
  (src i).filter fun x => decide (Cross src W i x r)

theorem mem_starts {i x} : x ∈ starts src W r i ↔ x ∈ src i ∧ Cross src W i x r := by
  classical
  simp [starts]

def factor (r : ℕ) := 256*r

theorem select (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) k)
    (low : 7 ≤ k) (pos : 0 < r) (W : ℕ) :
    ∃ rows, Core rows src k ∧ (∀ i, (rows i).Sublist (src i)) ∧
      (∑ i, (starts src W r i).length) ≤ factor r * ∑ i, (rows i).length ∧
      ∀ i x, x ∈ rows i →
        ∃ y a, Route src x y a ∧ a.Nodup ∧ a.length ≤ r ∧
          y ∈ src i ∧ block src W i y < block src W i x ∧ ∀ j ∈ a, rows j = [] := by
  classical
  let S := starts src W r
  have sub (i) : (S i).Sublist (src i) := List.filter_sublist
  choose q y a spec using shortest src W r
  let bad (e : Fin p × Fin n) :=
    if (q e.1 e.2).val ≤ r then (a e.1 e.2).toFinset else ∅
  have off (e) : e.1 ∉ bad e := by
    unfold bad
    split
    · exact fun m => (spec _ _).1 (List.mem_toFinset.mp m)
    simp
  have size (e) : (bad e).card ≤ r := by
    unfold bad
    split
    · rename_i small
      exact (List.toFinset_card_le _).trans (((spec _ _).2.2.2 (by omega)).2.2.1.trans small)
    simp
  obtain ⟨kept,part,mass,cut⟩ := cut_incidence Prod.fst (fun i => (sub i).nodup (ss i)) pos bad off size
  have inside i := (part i).trans (sub i)
  have nd i := (inside i).nodup (ss i)
  have ok : BridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (paths := src) (kept := kept) (half := false) ss inside free
  obtain ⟨rows,small,charge,cycle⟩ := eliminate_cycles kept nd (by decide : 0 < 2)
    (fun _ le => ok (by omega))
  have incl i := (small i).trans (inside i)
  have valid : BridgeFree (Before rows) k :=
    localOrderAdmissible_of_sublist (paths := src) (kept := rows) (half := false) ss incl free
  have one := cycle.unique (by decide) (fun _ le => valid (by omega))
  have core : Core rows src k := ⟨⟨one,cycle,valid,low⟩,free,
    fun {i _ _} e => listBefore_of_sublist (ss i) (incl i) e⟩
  refine ⟨rows,core,incl,?_,?_⟩
  · refine mass.trans ((Nat.mul_le_mul_left _ charge).trans_eq ?_)
    unfold factor
    ring
  intro i x hx
  have keep := (small i).subset hx
  have ret := (mem_starts.mp ((part i).subset keep)).2
  have bound := (spec i x).2.2.1 r (by omega) ret
  obtain ⟨route,unique,len,on,less⟩ := (spec i x).2.2.2 (by omega)
  refine ⟨_,_,route,unique,len.trans bound,on,less,?_⟩
  intro j m
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  have dis := cut _ _ keep _ _ ((small j).subset hz)
  apply dis
  simpa [bad,bound] using m

/-- A seventh-power bound above a linear threshold. The hypotheses
concern the original input only. No uniqueness of intersections,
bounds on occurrences, or absence of cycles is assumed. -/
theorem count (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) k)
    (budget : 2*r+7 ≤ k) (pos : 0 < r) (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex src W) ≤ 3*p) :
    let B := ∑ i, (starts src W r i).length
    factor r * 96 * max n p ≤ B → B^7 ≤ (factor r * 96)^7 * (n*p)^4 := by
  intro B large
  obtain ⟨rows,core,sub,share,back⟩ := select ss free (by omega) pos W
  have positive : 0 < factor r := Nat.mul_pos (by decide) pos
  rw [mul_assoc] at large
  have bound := volume ss core sub budget hn hp slots back
    (Nat.le_of_mul_le_mul_left (large.trans share) positive)
  refine (Nat.pow_le_pow_left share 7).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ bound

end OnlineReachabilityPreservers.Crossing
