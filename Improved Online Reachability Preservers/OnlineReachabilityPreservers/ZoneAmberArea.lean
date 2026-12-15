import OnlineReachabilityPreservers.ZoneAmberPacking
import OnlineReachabilityPreservers.ZinniaRectangle

/-! Charge every distinct screened triangle simultaneously at the turn opposite its latest path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
noncomputable def box (t : Corner rows) : Finset (Ends n) :=
  starts t ×ˢ (univ.filter fun v => Before rows t.j t.y v)

theorem inside {t : Corner rows} (h : Screen t) : box t ⊆ gaps rows := by
  intro e he
  obtain ⟨a,b⟩ := mem_product.mp he
  exact mem_filter.mpr ⟨mem_univ _,(h _ _ (mem_filter.mp a).2 (mem_filter.mp b).2).1⟩

theorem overlap {t r : Corner rows} (ht : Peak t) (hr : Peak r)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    {e : Ends n} (l : e ∈ box t) (q : e ∈ box r) : t = r := by
  obtain ⟨a,b⟩ := mem_product.mp l
  obtain ⟨c,d⟩ := mem_product.mp q
  have x := (mem_filter.mp a).2
  have y := (mem_filter.mp b).2
  have u := (mem_filter.mp c).2
  have v := (mem_filter.mp d).2
  have eq := (ht.1.1 _ _ x y).unique (hr.1.1 _ _ u v) x.right y u.right v
  exact pair ht hr one free eq.1 eq.2.1

theorem area {L : Type} [Fintype L] (f : L → Corner rows) (inj : Function.Injective f)
    (ht : ∀ l, Peak (f l)) (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (S : Finset (Ends n)) (sub : ∀ l, box (f l) ⊆ S) :
    (∑ l, (box (f l)).card) ≤ (gaps rows ∩ S).card := by
  let g := fun l => box (f l)
  have dis : Set.PairwiseDisjoint (↑(univ : Finset L)) g := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b => ne (inj (overlap (ht i) (ht j) one free a b))
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr fun l _ => subset_inter (inside (ht l).1.1) (sub l))

theorem short {B : ℕ} (many : ¬ Sparse rows B)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    ∃ t : Corner rows, Peak t ∧ (B+1)*(box t).card ≤ (gaps rows).card := by
  obtain ⟨f,h,k⟩ := not_not.mp many
  have inj : Function.Injective f := fun i j e =>
    k.eq (v := ((f i).i,(f i).x)) (by simp [Yew.marks]) (by rw [← e]; simp [Yew.marks])
  have top := area f inj h one free univ (fun _ => subset_univ _)
  rw [inter_univ] at top
  obtain ⟨i,_,best⟩ := exists_min_image univ (fun i => (box (f i)).card) univ_nonempty
  have lo := sum_le_sum (s := univ) fun j hj => best j hj
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lo
  exact ⟨f i,h i,lo.trans top⟩

end OnlineReachabilityPreservers.Amber
