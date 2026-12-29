import VFTEmulators.Expansion
import VFTEmulators.Algorithms
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace VFTEmulators
open Finset
open scoped ENNReal
variable {V : Type*} {G H : Graph V} {F : Finset V} {x y : V} {a : ℝ≥0∞}

theorem reach_closed {C : V → Prop} (hx : C x) (p : Route G unitW F x y a)
    (closed : ∀ u v, C u → Adj G u v → v ∉ F → C v) : C y := by
  induction p with
  | nil => exact hx
  | cons _ e q ih => exact ih (closed _ _ hx e q.start)

theorem isolated_required (hxy : x ≠ y)
    (closed : ∀ u v, (u = x ∨ u = y) → Adj G u v → v ∉ F → v = x ∨ v = y)
    (finite : cost G H unitW F x y < ∞) : Adj H x y := by
  obtain ⟨m,_,p⟩ := attained (fun _ _ _ => repriced_nat) finite
  have aux : ∀ c, Route H (dist G unitW F) F x y c → c < ∞ → Adj H x y := by
    intro c r fin
    cases r with
    | nil => contradiction
    | @cons _ z _ _ _ e _ =>
      have h := (ENNReal.add_lt_top.mp fin).1
      obtain ⟨_,_,q⟩ := attained (fun _ _ _ => unit_nat) h
      rcases reach_closed (C := fun u => u = x ∨ u = y) (.inl rfl) q closed with h | h
      · exact (e.1 h.symm).elim
      · exact h ▸ e
  exact aux _ p (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _))

theorem finite_on_edges {f t : ℕ} (h : Emulator G H unitW f t)
    (g : Adj G x y) (hf : F.card ≤ f) (hx : x ∉ F) (hy : y ∉ F) :
    cost G H unitW F x y < ∞ := by
  have d : dist G unitW F x y ≤ 1 := edge unitW hx hy g
  have e := (h F hf x y hx hy).2
  exact lt_of_le_of_lt (e.trans ((mul_le_mul' le_rfl d).trans_eq (mul_one _)))
    (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _))

abbrev Block (m s : ℕ) := Fin m × Bool × Fin s

noncomputable def blocks (m s : ℕ) : Graph (Block m s) :=
  (univ.filter fun p : Block m s × Block m s => p.1 ≠ p.2 ∧ p.1.1 = p.2.1).image fun p => s(p.1,p.2)

variable {m s : ℕ}

theorem blocks_adj (u v : Block m s) :
    Adj (blocks m s) u v ↔ u ≠ v ∧ u.1 = v.1 := by
  constructor
  · rintro ⟨hne,h⟩
    obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp h
    have eq : x.1 = y.1 := (mem_filter.mp hxy).2.2
    change s(x,y) = s(u,v) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hne,eq⟩
    · exact ⟨hne,eq.symm⟩
  · rintro ⟨hne,h⟩
    exact ⟨hne,mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hne,h⟩,rfl⟩⟩

theorem blocks_forced {J : Graph (Block m s)} {f t : ℕ} (h : Emulator (blocks m s) J unitW f t)
    (hf : 2*s ≤ f+2) {u v : Block m s} (g : Adj (blocks m s) u v) : Adj J u v := by
  let B := (univ : Finset (Bool × Fin s)).image (fun z => (u.1,z))
  have eq := ((blocks_adj u v).mp g).2
  have sub : ({u,v} : Finset (Block m s)) ⊆ B := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with h | h <;> subst x
    · exact mem_image.mpr ⟨u.2,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨v.2,mem_univ _,Prod.ext eq rfl⟩
  let F := B \ {u,v}
  have hb : B.card ≤ 2*s := card_image_le.trans (by simp)
  have hc := card_sdiff_add_card_eq_card sub
  rw [card_pair g.1] at hc
  have hF : F.card ≤ f := by unfold F; omega
  apply isolated_required g.1 _ (finite_on_edges h g hF (by simp [F]) (by simp [F]))
  intro x y hx e hy
  have hxy := ((blocks_adj x y).mp e).2
  have hu : u.1 = x.1 := by rcases hx with rfl | rfl <;> simp_all
  have hmem : y ∈ B := mem_image.mpr ⟨y.2,mem_univ _,Prod.ext (hu.trans hxy) rfl⟩
  simpa [F,hmem,or_iff_not_imp_left] using hy

def cross (p : Fin m × Fin s × Fin s) : Sym2 (Block m s) :=
  Sym2.mk (p.1,false,p.2.1) (p.1,true,p.2.2)

theorem block_lower {J : Graph (Block m s)} {f t : ℕ}
    (h : Emulator (blocks m s) J unitW f t) (hf : 2*s ≤ f+2) :
    m*(s*s) ≤ J.card := by
  have hi : Function.Injective (cross (m := m) (s := s)) := by
    rintro ⟨a,b,c⟩ ⟨d,e,j⟩ he
    simp [cross] at he
    exact Prod.ext he.1.1 (Prod.ext he.1.2 he.2.2)
  have sub : univ.image cross ⊆ J := by
    intro e he
    obtain ⟨⟨a,b,c⟩,_,rfl⟩ := mem_image.mp he
    exact (blocks_forced h hf ((blocks_adj (a,false,b) (a,true,c)).mpr ⟨by simp,rfl⟩)).2
  have hc := card_le_card sub
  rw [card_image_of_injective _ hi] at hc
  simpa using hc

end VFTEmulators
