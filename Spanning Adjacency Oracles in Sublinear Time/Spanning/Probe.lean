import Spanning.Stages
import Spanning.MergeAll

/-! The tests use two name lookups, two counts and, for the extra k-stage
mask, the retained decoders. No extensional block enumeration is needed
to decide whether a sample is successful. -/
namespace Spanning.Sampling
open Finset State
variable {V : Type} [DecidableEq V] [Fintype V] {s t : State V} {a : V → Row V}

def current (a : V → Row V) (names : V → V) (b : ℕ) (x : V) :=
  let r := (a (names x)).count
  decide (2^b ≤ r ∧ r < 2^(b+1))

def useful (a : V → Row V) (names : V → V) (b : ℕ) (e : V × V) :=
  let x := names e.1
  let y := names e.2
  let mass := min (a x).count (a y).count
  decide (x ≠ y ∧ 2^b ≤ mass ∧ mass < 2^(b+1))

theorem Named.current_iff (ok : Named t a) (r : Represents s t) (b : ℕ) (x : V) :
    current a t.label b x = true ↔ s.active b x := by
  simp only [current,ok.size,decide_eq_true_eq,active,mass,r.block_eq]

theorem Named.useful_iff (ok : Named t a) (r : Represents s t) {G : Graph V}
    {e : V × V} (hg : e ∈ G) (b : ℕ) :
    useful a t.label b e = true ↔ e ∈ successes G s b := by
  rw [successes,mem_filter]
  simp only [useful,ok.size,decide_eq_true_eq,hg,true_and,smaller,mass,r.block_eq,ne_eq,r.labels]

theorem Named.or_mask (ok : Named t a) (r : Represents s t) {G : Graph V}
    {e : V × V} (hg : e ∈ G) (b : ℕ) (prior : List (State V)) :
    (useful a t.label b e && !(prior.any (fun z => z.query e))) = true ↔
      e ∈ successes (G \ answers G prior) s b := by
  have m := ok.useful_iff r hg b
  rw [Bool.and_eq_true,m]
  simp only [successes,mem_filter,mem_sdiff,answers,hg,true_and,Bool.not_eq_true']
  cases (prior.any fun z => z.query e) <;> simp

theorem Named.assemble (ok : Named t a) (b : ℕ) (order : List V)
    (listed : order.toFinset = univ) (unique : order.Nodup) (base : V) (d : V → ℕ) :
    let activeList := order.filter (current a t.label b)
    activeList.length ≤ Fintype.card V ∧
      Ok (populate base d activeList) (vertices t b) d := by
  intro activeList
  have eq : activeList.toFinset = vertices t b := by
    ext x
    have h : x ∈ order := List.mem_toFinset.mp (by rw [listed]; exact mem_univ _)
    simp only [activeList,List.mem_toFinset,List.mem_filter,h,true_and,
      ok.current_iff (Represents.refl t),vertices,mem_filter,mem_univ]
  have nd : activeList.Nodup := unique.filter _
  rw [← eq]
  exact ⟨by rw [← List.toFinset_card_of_nodup nd]; exact card_le_univ _,
    populate_ok _ _ _ nd⟩

end Spanning.Sampling
