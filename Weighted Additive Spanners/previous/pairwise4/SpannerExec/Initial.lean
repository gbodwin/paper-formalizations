import SpannerExec.Exact
import WeightedAdditive
open Finset
namespace WA.Exec
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}
def degree (n : ℕ) := if n = 0 then 0 else Nat.sqrt (n-1)+1

theorem degree_bounds (n : ℕ) : n ≤ (degree n)^2 ∧ (degree n)^2 ≤ 2^2*n := by
  by_cases hn : n = 0
  · simp [hn,degree]
  rw [degree,ite_eq_right hn]
  refine ⟨by have h : n-1 < (Nat.sqrt (n-1)+1)^2 := Nat.lt_succ_sqrt' (n-1); omega,?_⟩
  have lo : (Nat.sqrt (n-1))^2 ≤ n-1 := by simpa [sq] using Nat.sqrt_le (n-1)
  have le : Nat.sqrt (n-1) ≤ (Nat.sqrt (n-1))^2 := Nat.le_self_pow (by decide) _
  rw [show (Nat.sqrt (n-1)+1)^2 = (Nat.sqrt (n-1))^2 + 2*Nat.sqrt (n-1)+1 by ring]
  omega

def pick (f : V → ℚ) (S : Finset V) : ℕ → Finset V
  | 0 => ∅
  | d+1 =>
    match least f (S.sort (· ≤ ·)) with
    | none => ∅
    | some x => insert x (pick f (S.erase x) d)

omit [Fintype V] in
theorem pick_spec (f : V → ℚ) (S : Finset V) (d : ℕ) :
    pick f S d ⊆ S ∧ #(pick f S d) ≤ d ∧
    ∀ y ∈ S, y ∉ pick f S d → #(pick f S d) = d ∧ ∀ r ∈ pick f S d, f r ≤ f y := by
  induction d generalizing S with
  | zero => simp [pick]
  | succ d ih =>
    rw [pick]
    cases e : least f (S.sort (· ≤ ·)) with
    | none =>
      refine ⟨empty_subset _,by simp,?_⟩
      intro y hy _
      obtain ⟨_,h,_⟩ := least_le f ((mem_sort (· ≤ ·)).mpr hy)
      simp [e] at h
    | some x =>
      have hx := (mem_sort (· ≤ ·)).mp (least_mem e)
      obtain ⟨sub,sz,best⟩ := ih (S.erase x)
      have ne := notMem_mono sub (notMem_erase x S)
      simp only [card_insert_of_notMem ne]
      refine ⟨insert_subset hx (sub.trans (erase_subset ..)),by omega,?_⟩
      intro y hy hn
      obtain ⟨neq,out⟩ := not_or.mp (mt mem_insert.mpr hn)
      obtain ⟨count,le⟩ := best y (mem_erase.mpr ⟨neq,hy⟩) out
      refine ⟨by omega,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|mem
      · obtain ⟨_,he,price⟩ := least_le f ((mem_sort (· ≤ ·)).mpr hy)
        rw [e] at he
        exact (Option.some.inj he).symm ▸ price
      exact le _ mem

def selected (N : Network V) (d : ℕ) (x : V) :=
  pick (fun y => N.w s(x,y)) (univ.filter fun y => s(x,y) ∈ N.E) d

def initial (N : Network V) (d : ℕ) : Ed V :=
  univ.biUnion fun x => (selected N d x).image fun y => s(x,y)

theorem initial_spec (N : Network V) (d : ℕ) :
    Initialized N.real (initial N d) d ∧ Light N.real (initial N d) d ∧
    #(initial N d) ≤ Fintype.card V * d := by
  have spec (x : V) : selected N d x ⊆ nbr N.real.E x ∧ #(selected N d x) ≤ d ∧
      ∀ y ∈ nbr N.real.E x, y ∉ selected N d x → #(selected N d x) = d ∧
        ∀ z ∈ selected N d x, N.real.w s(x,z) ≤ N.real.w s(x,y) := by
    have eq : nbr N.real.E x = univ.filter (fun y => s(x,y) ∈ N.E) := by
      ext; simp [Network.real]
    rw [eq]
    obtain ⟨sub,sz,good⟩ := pick_spec (fun z => N.w s(x,z))
      (univ.filter fun y => s(x,y) ∈ N.E) d
    refine ⟨sub,sz,fun y hy hn => ?_⟩
    obtain ⟨c,h⟩ := good y hy hn
    exact ⟨c,fun z hz => Rat.cast_le.mpr (h z hz)⟩
  have included : ∀ x y, y ∈ selected N d x → s(x,y) ∈ initial N d :=
    fun x _ h => mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ h⟩
  refine ⟨⟨selected N d,spec,?_⟩,⟨?_,?_⟩,?_⟩
  · ext; simp [initial]
  · intro e he
    obtain ⟨u,_,h⟩ := mem_biUnion.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_nbr.mp ((spec u).1 hv)
  · intro u v e ne
    obtain ⟨eq,le⟩ := (spec u).2.2 v (mem_nbr.mpr e) (mt (included u v) ne)
    exact ⟨_,eq,fun z hz => ⟨included u z hz,le _ hz⟩⟩
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul univ (fun x => #((selected N d x).image fun y => s(x,y))) d
    (fun x _ => card_image_le.trans (spec x).2.1)


end WA.Exec
