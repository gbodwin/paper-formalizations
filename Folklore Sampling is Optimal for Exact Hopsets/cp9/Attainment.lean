import Folklore
import Mathlib.Data.Finset.Max
namespace BH.Sample
open Finset
variable {V : Type} {G : Network V} {u v : V}

def Single (G : Network V) := ∀ ⦃u v x y⦄, G u v x → G u v y → x=y

theorem unique_cost (h : Single G) {s t : V} {x y : ℝ} {l : List V}
    (a : Route G s t x l) (b : Route G u t y l) : s=u ∧ x=y := by
  induction a generalizing u y with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    cases b with
    | cons e' p =>
      obtain ⟨eq,rfl⟩ := ih p
      subst_vars
      exact ⟨rfl,by rw [h e e']⟩

variable [Fintype V]
theorem bounded_lists (n : ℕ) : ∃ B : Finset (List V), ∀ l : List V, l.length ≤ n → l ∈ B := by
  classical
  induction n with
  | zero =>
    refine ⟨{[]},?_⟩
    intro l hl
    simp_all
  | succ n ih =>
    obtain ⟨B,hb⟩ := ih
    refine ⟨insert [] ((univ ×ˢ B).image fun p : V × List V => p.1 :: p.2),?_⟩
    rintro (_|⟨a,l⟩) hl
    · exact mem_insert_self _ _
    · simp only [List.length_cons] at hl
      exact mem_insert_of_mem (mem_image.mpr ⟨(a,l),mem_product.mpr ⟨mem_univ _,hb l (by omega)⟩,rfl⟩)

theorem shorten (hg : Nonneg G) {x l} (a : Route G u v x l) :
    ∃ y q, Route G u v y q ∧ y ≤ x ∧ q.length ≤ Fintype.card V := by
  classical
  have possible : ∃ m, ∃ y q, Route G u v y q ∧ y ≤ x ∧ q.length=m := ⟨_,x,l,a,le_rfl,rfl⟩
  obtain ⟨y,q,b,hy,hq⟩ := Nat.find_spec possible
  have nodup : q.Nodup := by
    apply simple hg b
    intro c z hz hc
    rw [hq]
    exact Nat.find_min' possible ⟨_,_,hz,hc.trans hy,rfl⟩
  exact ⟨_,_,b,hy,(List.toFinset_card_of_nodup nodup).ge.trans (card_le_univ _)⟩

theorem attained (hg : Nonneg G) (hs : Single G) {x l} (a : Route G u v x l) :
    ∃ w, MinCost G u v w := by
  classical
  obtain ⟨B,hB⟩ := bounded_lists (V:=V) (Fintype.card V)
  let good := fun q => ∃ w, Route G u v w q
  let cost := fun q => if h : good q then h.choose else (0:ℝ)
  let S := B.filter good
  have ok (q) (h : good q) : Route G u v (cost q) q := by
    unfold cost
    simp only [h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨w,q,p,_,hq⟩ := shorten hg a
  have hn : S.Nonempty := ⟨q,mem_filter.mpr ⟨hB q hq,w,p⟩⟩
  obtain ⟨z,hz,low⟩ := S.exists_min_image cost hn
  refine ⟨cost z,⟨z,ok z (mem_filter.mp hz).2⟩,?_⟩
  intro c r b
  obtain ⟨d,s,ps,hd,hss⟩ := shorten hg b
  have he : cost s = d := (unique_cost hs (ok s ⟨d,ps⟩) ps).2
  exact (low s (mem_filter.mpr ⟨hB s hss,d,ps⟩)).trans (he.le.trans hd)

theorem reachable_upper (G : Network V) (hg : Nonneg G) (hs : Single G)
    (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hc : Fintype.card V = n) :
    ∃ H : Finset (V × V), H.card ≤ p ∧ ExactDirected G H (hops n p) ∧
      ∀ u v, (∃ x l, Route G u v x l) →
        ∃ w l, MinCost G u v w ∧ Route (Added G H) u v w l ∧ l.length ≤ hops n p := by
  obtain ⟨H,b,ex⟩ := theorem3 G hg n p hn hp hc
  refine ⟨H,b,ex,?_⟩
  rintro s t ⟨x,l,a⟩
  obtain ⟨w,hw⟩ := attained hg hs a
  obtain ⟨q,r,hq⟩ := ex.2 _ _ _ hw
  exact ⟨w,q,hw,r,hq⟩

end BH.Sample
#print axioms BH.Sample.reachable_upper
#check BH.Sample.theorem1
#check BH.Sample.theorem3
#check BH.Sample.theorem3_approx
#check BH.Sample.reachable_upper
#print BH.Sample.ExactDirected
#print BH.Sample.Shortcut
#print BH.Sample.hops
#print BH.Sample.rounds
