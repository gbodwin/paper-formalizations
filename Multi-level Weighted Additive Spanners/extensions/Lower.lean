import Base
namespace MLWAS.Continuous.Original
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {T : Finset V} {H : Edges V} {B : ℝ}

theorem one_component (root : V) (mem : root ∈ T)
    (conn : ∀ x ∈ T, ∃ d, Walk G G.E root x d) :
    T.card - 1 ≤ G.E.card := by
  have ex : ∀ x ∈ T.erase root, ∃ y, s(x,y) ∈ G.E ∧ dist0 G root y < dist0 G root x := by
    intro x hx
    obtain ⟨ne,u⟩ := mem_erase.mp hx
    obtain ⟨_,w⟩ := conn x u
    obtain ⟨y,e,a,_⟩ := descent w ne
    refine ⟨_,e,?_⟩
    rw [← a]
    exact lt_add_of_pos_left _ (G.bounds _ e).1
  let f := fun x => if h : x ∈ T.erase root then (ex x h).choose else x
  have prop : ∀ x ∈ T.erase root,
      s(x,f x) ∈ G.E ∧ dist0 G root (f x) < dist0 G root x := by
    intro x hx
    unfold f
    rw [dite_eq_left hx]
    exact (ex x hx).choose_spec
  rw [← card_erase_of_mem mem]
  apply card_le_card_of_injOn (fun x => s(x,f x))
  · exact fun x hx => (prop x hx).1
  · intro x hx y hy e
    rcases Sym2.eq_iff.mp e with h|⟨l,r⟩
    · exact h.1
    have u := (prop x hx).2
    have v := (prop y hy).2
    rw [r] at u
    rw [← l] at v
    exact (u.not_ge v.le).elim

def linked (G : Graph V) (T : Finset V) :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ d, Walk G G.E x y d

theorem source_lower (conn : linked G T) (ok : Spans G H B T) :
    T.card - 1 ≤ H.card := by
  rcases T.eq_empty_or_nonempty with rfl|⟨r,hr⟩
  · simp
  let A : Graph V := ⟨H,G.w,G.W,G.pos,fun x h => G.loopless x (ok.1 h),
    fun e h => G.bounds e (ok.1 h)⟩
  apply one_component (G:=A) r hr
  intro x hx
  obtain ⟨_,w⟩ := conn r hr x hx
  obtain ⟨_,q,_⟩ := ok.2 r hr x hx _ w
  exact ⟨_,Cube.convert_walk q A rfl⟩

theorem subset_price [Fintype V] (conn : linked G T) (big : 2 ≤ T.card)
    (ok : Spans G H (2*G.W) T) :
    Spans G (Pack.solve G T) (2*G.W) T ∧
    ((Pack.solve G T).card:ℝ) * Real.sqrt T.card ≤
      4 * Pack.factor G * Fintype.card V * H.card := by
  obtain ⟨sp,sz⟩ := Pack.solver G T
  refine ⟨sp,?_⟩
  have le : (active G T).card ≤ T.card := card_filter_le ..
  have lower := source_lower conn ok
  have two : (T.card:ℝ) ≤ 2*H.card := by exact_mod_cast (show T.card ≤ 2*H.card by omega)
  calc
    _ ≤ (2 * Pack.factor G * Fintype.card V * Real.sqrt T.card) * Real.sqrt T.card := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply sz.trans
      gcongr
    _ = 2 * Pack.factor G * (Fintype.card V:ℝ) * T.card := by
      rw [mul_assoc,Real.mul_self_sqrt (by positivity)]
    _ ≤ 2 * Pack.factor G * (Fintype.card V:ℝ) * (2*H.card) := by gcongr
    _ = _ := by ring

end
end MLWAS.Continuous.Original
