import Directed.Parallel

namespace Directed
open Finset
variable {V : Type} {m : V → ℕ} {G : V → V → Prop}

/-- Each vertex is replaced by a nonempty directed chain. -/
def series (G : V → V → Prop) (m : V → ℕ) (p q : Copies m) :=
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨
  (G p.1 q.1 ∧ p.2.val + 1 = m p.1 ∧ q.2.val = 0)

def start (hm : ∀ x, 0 < m x) (x : V) : Copies m := ⟨x, 0, hm x⟩
def stop (hm : ∀ x, 0 < m x) (x : V) : Copies m := ⟨x, m x - 1, by have := hm x; omega⟩

theorem stop_val (hm : ∀ x, 0 < m x) (x : V) :
    (stop hm x).2.val + 1 = m x := Nat.sub_add_cancel (hm x)

def fibre (m : V → ℕ) (S : Finset V) := S.sigma (fun x => (univ : Finset (Fin (m x))))

theorem chain (hm : ∀ x, 0 < m x) {S : Finset V} {x : V} (hx : x ∈ S)
    (i : Fin (m x)) : Can (series G m) (fibre m S) ⟨x,i⟩ (stop hm x) := by
  by_cases he : i.val + 1 = m x
  · have h : i = (stop hm x).2 := Fin.ext (by have := stop_val hm x; omega)
    rw [h]
    exact .refl _
  have hlt : i.val + 1 < m x := by omega
  let j : Fin (m x) := ⟨i.val + 1,hlt⟩
  exact .step (v := ⟨x,j⟩) (.inl ⟨rfl,rfl⟩) (mem_sigma.mpr ⟨hx,mem_univ _⟩)
    (chain hm hx j)
termination_by m x - i.val
decreasing_by omega

theorem lift_series (hm : ∀ x, 0 < m x) {S : Finset V} {a b : V}
    (h : Can G S a b) (hne : a ≠ b) :
    Can (series G m) (fibre m S) (stop hm a) (start hm b) := by
  induction h with
  | refl => contradiction
  | edge e => exact .edge (.inr ⟨e,stop_val hm _,rfl⟩)
  | @step a x b e hx _ ih =>
    by_cases eq : x = b
    · subst x
      exact .edge (.inr ⟨e,stop_val hm _,rfl⟩)
    exact .step (v := start hm x) (.inr ⟨e,stop_val hm _,rfl⟩)
      (mem_sigma.mpr ⟨hx,mem_univ _⟩)
      ((chain hm hx (start hm x).2).join (mem_sigma.mpr ⟨hx,mem_univ _⟩) (ih eq))

private def Prefix (T : Finset (Copies m)) (p : Copies m) :=
  ∀ i : Fin (m p.1), i.val ≤ p.2.val → (⟨p.1,i⟩ : Copies m) ∈ T

private def Inv (G : V → V → Prop) (T : Finset (Copies m)) (U : Finset V) (p t : Copies m) :=
  (p.2.val + 1 = m p.1 → Can G U p.1 t.1) ∧
  (Prefix T p → p = t ∨ (p.1 ∈ U ∧ Can G U p.1 t.1))

private theorem advance {T : Finset (Copies m)} {U : Finset V} {p q t : Copies m}
    (hu : ∀ x, (∀ i : Fin (m x), (⟨x,i⟩ : Copies m) ∈ T) → x ∈ U)
    (ht : t.2.val = 0) (e : series G m p q) (hq : q = t ∨ (q ∈ T ∧ Inv G T U q t)) :
    Inv G T U p t := by
  rcases p with ⟨x,i⟩
  rcases q with ⟨y,j⟩
  rcases e with ⟨rfl,hij⟩ | ⟨hxy,hend,hstart⟩
  · change i.val + 1 = j.val at hij
    constructor
    · intro h
      change i.val + 1 = m x at h
      have hj : j.val < m x := j.isLt
      omega
    · intro hp
      have hn : (⟨x,j⟩ : Copies m) ≠ t := by rintro rfl; change j.val = 0 at ht; omega
      obtain ⟨hj,hq'⟩ := hq.resolve_left hn
      have hpre : Prefix T ⟨x,j⟩ := by
        intro k hk
        change k.val ≤ j.val at hk
        by_cases hke : k = j
        · subst k
          exact hj
        · apply hp
          change k.val ≤ i.val
          have : k.val ≠ j.val := fun h => hke (Fin.ext h)
          omega
      exact .inr ((hq'.2 hpre).resolve_left hn)
  · have h : Can G U x t.1 := by
      rcases hq with rfl | ⟨hj,hq'⟩
      · exact .edge hxy
      have hpre : Prefix T ⟨y,j⟩ := by
        intro k hk
        change k.val ≤ j.val at hk
        change j.val = 0 at hstart
        have he : k = j := Fin.ext (by omega)
        subst k
        exact hj
      rcases hq'.2 hpre with rfl | ⟨hy,hc⟩
      · exact .edge hxy
      · exact .step hxy hy hc
    refine ⟨fun _ => h,fun hp => .inr ⟨hu x ?_,h⟩⟩
    intro k
    apply hp
    change k.val ≤ i.val
    change i.val + 1 = m x at hend
    omega

theorem project_series {T : Finset (Copies m)} {U : Finset V}
    (hu : ∀ x, (∀ i : Fin (m x), (⟨x,i⟩ : Copies m) ∈ T) → x ∈ U)
    {p t : Copies m} (h : Can (series G m) T p t)
    (hp : p.2.val + 1 = m p.1) (ht : t.2.val = 0) : Can G U p.1 t.1 := by
  suffices Inv G T U p t from this.1 hp
  clear hp
  induction h with
  | refl => exact ⟨fun _ => .refl _,fun _ => .inl rfl⟩
  | edge e => exact advance hu ht e (.inl rfl)
  | step e hq _ ih => exact advance hu ht e (.inr ⟨hq,ih ht⟩)
end Directed
