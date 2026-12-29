import EpicFail.Boundary

noncomputable section
open scoped ENNReal
namespace EpicFail.WeightChoice
variable {V : Type*} {E H : Edges V} {w a : Weight V} {t : ℕ}

/-- §1. Even if the shortcut weights are chosen freely, noncontraction
forces each weight to dominate the canonical one. -/
theorem optimal (h : Approximates E H w a t) :
    (∀ e ∈ H, update E w e ≤ a e) ∧
    (∀ x y, dist H (update E w) x y ≤ dist H a x y) ∧ Emulator E H w t := by
  have edge : ∀ x y, s(x,y) ∈ H → dist E w x y ≤ a s(x,y) :=
    fun x y he => (h x y).1.trans (direct he)
  have better : ∀ x y, dist H (update E w) x y ≤ dist H a x y :=
    fun _ _ => compare_cost fun x y he => (updated_eq he).le.trans (edge x y he)
  refine ⟨?_,better,fun x y => ⟨updated_ge _ _ _ _ _,(better x y).trans (h x y).2⟩⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => exact edge _ _ he

/-- Weights may be chosen separately after each fault set. -/
theorem arbitrary [DecidableEq V] (f : ℕ) :
    EFT E H w f t ↔ ∀ F ⊆ E, F.card ≤ f → ∃ b, Approximates (E \ F) H w b t :=
  ⟨fun h F sub le => ⟨_,h F sub le⟩,fun h F sub le =>
    (optimal (h F sub le).choose_spec).2.2⟩

abbrev U := Fin 3
def path : Edges U := {s(0,1),s(1,2)}
def graph : Edges U := insert s(0,2) path
def order : List (Sym2 U) := [s(0,2),s(1,2),s(0,1)]

/-- §1.1.1. Even with strictly positive weights, reweighting a failed edge
can preserve its old weight. The two short sides have length one and the
long side has length two. -/
theorem unchanged :
    let b := update path Short.unit
    let F : Edges U := {s(0,2)}
    F ⊆ graph ∧ F.card = 1 ∧ (∀ e ∈ graph, 0 < b e ∧ b e < ∞) ∧
    update graph b s(0,2) = 2 ∧ update (graph \ F) b s(0,2) = 2 := by
  have short (x y : U) (ne : x ≠ y) (he : s(x,y) ∈ path) :
      dist path Short.unit x y = 1 := le_antisymm (direct he) (Short.one ne)
  have a := short 0 1 (by decide) (by decide)
  have c := short 1 2 (by decide) (by decide)
  have d : dist path Short.unit 0 2 = 2 := by
    apply le_antisymm _ (Short.two (by decide) (by decide))
    exact (triangle path Short.unit 0 1 2).trans (by rw [a,c]; norm_num)
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro e he
    simp only [graph,path,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp only [update_pair,a,c,d] <;> norm_num
  · rw [update_pair,updated_eq (by decide : s(0,2) ∈ graph),d]
  · rw [show graph \ ({s(0,2)} : Edges U) = path by decide,update_pair]
    refine le_antisymm ?_ (d ▸ updated_ge path path Short.unit 0 2)
    exact (triangle _ _ 0 1 2).trans (by
      rw [updated_eq (by decide : s(0,1) ∈ path),updated_eq (by decide : s(1,2) ∈ path),a,c]
      norm_num)

def rule : Rule U := Need true graph Short.unit 1 3

theorem skip : ¬ rule path s(0,2) := by
  rintro ⟨F,⟨sub,cap⟩,safe,bad⟩
  let J := graph \ F
  have edge (x y : U) (h : s(x,y) ∈ graph) (no : s(x,y) ∉ F) :
      dist J Short.unit x y ≤ 1 := direct (Finset.mem_sdiff.mpr ⟨h,no⟩)
  have s02 := edge 0 2 (by decide) (safe rfl)
  have bound : dist J Short.unit 0 1 + dist J Short.unit 1 2 ≤ 3 := by
    by_cases h : s(0,1) ∈ F
    · have no : s(1,2) ∉ F := by
        intro h'
        have size : 2 ≤ F.card := (by decide : 2 ≤ ({s(0,1),s(1,2)} : Edges U).card).trans
          (Finset.card_le_card (by simp [Finset.insert_subset_iff,h,h']))
        omega
      have b := edge 1 2 (by decide) no
      have a := triangle J Short.unit 0 2 1
      rw [dist_symm J Short.unit 2 1] at a
      exact (add_le_add (a.trans (add_le_add s02 b)) b).trans (by norm_num)
    · have a := edge 0 1 (by decide) h
      have b := triangle J Short.unit 1 0 2
      rw [dist_symm J Short.unit 1 0] at b
      exact (add_le_add a (b.trans (add_le_add a s02))).trans (by norm_num)
  apply bad.not_ge
  rw [update_pair]
  refine (triangle _ _ 0 1 2).trans ?_
  rw [updated_eq (by decide : s(0,1) ∈ path),updated_eq (by decide : s(1,2) ∈ path)]
  simpa only [Short.unit,Nat.cast_ofNat,mul_one] using bound

theorem needed (J : Edges U) (x y : U) (ne : x ≠ y)
    (iso : ∀ z, s(x,z) ∉ J) : rule J s(x,y) := by
  refine ⟨∅,⟨Finset.empty_subset _,by simp⟩,by simp,?_⟩
  rw [update_pair,cut_top (· = x) rfl (Ne.symm ne)
    (fun a b h _ he => (iso b (h ▸ he)).elim)]
  simp [Short.unit]

/-- The corrected greedy algorithm itself can output an EFT emulator
whose edge set fails to be an EFT spanner, even with all weights one. -/
theorem separation :
    order.Nodup ∧ Sorted order Short.unit ∧ order.toFinset = graph ∧
    run rule order = path ∧ EFT graph path Short.unit 1 3 ∧
    ¬ EFTSpanner graph path Short.unit 1 3 := by
  have eq : order.toFinset = graph := by decide
  have res : run rule order = path := by
    have a := needed ∅ 0 1 (by decide) (by decide)
    have b : rule {s(0,1)} s(1,2) := by
      rw [Sym2.eq_swap (a := (1:U)) (b := 2)]
      exact needed {s(0,1)} 2 1 (by decide) (by decide)
    rw [order,run,run,run,run,ite_eq_left a]
    rw [Finset.insert_empty, ite_eq_left b]
    rw [show ({s(1,2),s(0,1)} : Edges U) = path by decide,ite_eq_right skip]
  refine ⟨by decide,by simp [Sorted,order,Short.unit],eq,res,?_,?_⟩
  · have tmp := algorithm_one_correct (w := Short.unit) (f := 1) true eq (by decide : 0 < 2)
    rw [show 2*2-1 = (3:ℕ) by decide] at tmp
    change EFT graph (run rule order) Short.unit 1 3 at tmp
    rwa [res] at tmp
  · intro h
    let F : Edges U := {s(0,1)}
    have le := ((h.2 F (by decide) (by decide)).2 0 2).2
    have top : dist (path \ F) Short.unit 0 2 = ∞ := by
      apply cut_top (· = 0) rfl (by decide)
      intro a b ha _ he
      subst a
      exact (show ∀ z : U, s(0,z) ∉ path \ F by decide) b he |>.elim
    rw [top] at le
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3)
      (ne_top_of_le_ne_top (by simp [Short.unit]) (direct (w := Short.unit) (by decide : s(0,2) ∈ graph \ F)))
      (top_unique le)

end EpicFail.WeightChoice
