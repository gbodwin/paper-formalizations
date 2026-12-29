import EpicFail.Cloud
import EpicFail.Dispersion

noncomputable section
namespace EpicFail.Cloud
open Short Three
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A]
  {E H : Edges V} {c : V → A} {d f : ℕ}

def arcs (H : Edges V) :=
  (Finset.univ : Finset (V × V)).filter fun p => s(p.1,p.2) ∈ H

theorem arc_lower (E : Edges V) : E.card ≤ (arcs E).card := by
  refine Finset.card_le_card_of_injOn ends ?_ ?_
  · exact fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [spec]; exact he⟩
  · intro e _ g _ he
    exact (spec e).symm.trans ((congrArg (fun p : V × V => s(p.1,p.2)) he).trans (spec g))

theorem arc_upper (H : Edges V) : (arcs H).card ≤ 2*H.card := by
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun p : V × V => s(p.1,p.2)) (fun _ h => (Finset.mem_filter.mp h).2) 2 ?_
  intro e _
  obtain ⟨⟨x,y⟩,rfl⟩ := endpoints e
  refine le_trans ?_ (Finset.card_le_two (a := (x,y)) (b := (y,x)))
  apply Finset.card_le_card
  rintro ⟨u,v⟩ h
  have he := (Finset.mem_filter.mp h).2
  simpa only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] using Sym2.eq_iff.mp he

theorem mass (H : Edges V) (d : ℕ) :
    (∑ u : V, ∑ v : V, if s(u,v) ∈ H then d else 0) = (arcs H).card*d := by
  unfold arcs
  rw [← smul_eq_mul, ← Finset.sum_const,Finset.sum_filter,Fintype.sum_prod_type]

theorem fixed (ht : Thin E c) (hsize : ∀ x, (fiber c x).card ≤ d) (H : Edges V) (u x : V) :
    (Finset.univ.filter fun v => x ∈ charge E H c u v).card ≤ if s(u,x) ∈ H then d else 0 := by
  let S := Finset.univ.filter fun v => x ∈ charge E H c u v
  by_cases hn : S.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨he,hh,hx,ne⟩ := mem_charge.mp (Finset.mem_filter.mp hv).2
    rw [ite_eq_left hh]
    refine le_trans (Finset.card_le_card ?_) (hsize v)
    intro y hy
    obtain ⟨hey,_,hxy,_⟩ := mem_charge.mp (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht u x y v ne hey hxy he hx⟩
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp

theorem sum_charge (ht : Thin E c) (hsize : ∀ x, (fiber c x).card ≤ d) (H : Edges V) :
    (∑ u, ∑ v, (charge E H c u v).card) ≤ (arcs H).card*d := by
  rw [← mass]
  refine Finset.sum_le_sum fun u _ => ?_
  have eq : ∀ v, (charge E H c u v).card =
      ∑ x, if x ∈ charge E H c u v then (1:ℕ) else 0 := by intro v; simp [charge]
  simp_rw [eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.card_filter]
  exact fixed ht hsize H u x

/-- Global charging with no ambiguous choice of which cloud pair receives a shortcut. -/
theorem lower (se : ∀ x, s(x,x) ∉ E) (sh : ∀ x, s(x,x) ∉ H)
    (ht : Thin E c) (hsize : ∀ x, (fiber c x).card ≤ d) (hd : 0 < d) (hf : 4*(d-1) ≤ f)
    (hh : EFT E H unit f 3) : E.card ≤ 6*H.card := by
  have step : ∀ u v, (if s(u,v) ∈ E then d else 0) ≤
      (if s(u,v) ∈ H then d else 0) + (charge E H c u v).card + (charge E H c v u).card := by
    intro u v
    by_cases he : s(u,v) ∈ E
    · have hne : u ≠ v := by rintro rfl; exact se _ he
      have := dichotomy_refined sh ht hne he hsize hf hh
      rw [ite_eq_left he]
      by_cases hx : s(u,v) ∈ H
      · rw [ite_eq_left hx]; omega
      · rcases this.resolve_left hx with h|h <;> omega
    · simp [he]
  have sum := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => Finset.sum_le_sum (s := Finset.univ) (fun v _ => step u v))
  simp_rw [Finset.sum_add_distrib] at sum
  rw [mass,mass,Finset.sum_comm (f := fun u v => (charge E H c v u).card)] at sum
  have cap := sum_charge ht hsize H
  apply Nat.le_of_mul_le_mul_right _ hd
  have lo := Nat.mul_le_mul_right d (arc_lower E)
  have hi := Nat.mul_le_mul_right d (arc_upper H)
  linarith only [lo,sum,cap,hi]

end EpicFail.Cloud
