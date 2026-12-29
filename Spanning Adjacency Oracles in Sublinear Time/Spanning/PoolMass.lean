import Spanning.CloudLive

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [Fintype V] {s h : ℕ} {a b : PortPair V s}

open Classical in
noncomputable def pool (V : Type) [Fintype V] (s : ℕ) : Finset (World V s) :=
  univ.filter fun w => ∀ v, w.color v = true

theorem in_pool {w : World V s} : w ∈ pool V s ↔ ∀ v, w.color v = true := by
  classical
  simp [pool]

variable [DecidableEq V]

theorem slice (sz : Fintype.card V = 2*h) (a b : PortPair V s) :
    part (pool V s) (reply a) b = law a b h false := by
  ext w
  rw [part,mem_filter,in_pool,law,in_cloud]
  constructor
  · rintro ⟨e,m⟩
    refine ⟨⟨e,fun x _ _ => (e _).trans (e _).symm,?_⟩,?_⟩
    · intro v
      simp [e,sz]
      omega
    · intro u t
      obtain rfl := mem_singleton.mp t
      exact m
  · rintro ⟨⟨e,_,_⟩,g⟩
    exact ⟨e,g _ (mem_singleton_self _)⟩

theorem pool_le {c : PortPair V s} (ab : a ≠ b) (ac : a ≠ c) :
    (part (pool V s) (reply a) b).card ≤ (part (pool V s) (reply a) c).card := by
  let π := Equiv.swap b c
  refine card_le_card_of_injOn (transport π (Equiv.refl V)) ?_
    (transport_inj π (Equiv.refl V)).injOn
  intro w m
  obtain ⟨hw,e⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨in_pool.mpr ((in_pool (w := w)).mp hw),?_⟩
  have t := w.M.move_pair π a
  unfold reply at e
  have fx : π a = a := Equiv.swap_apply_of_ne_of_ne ab ac
  rw [fx,e,show π b = c from Equiv.swap_apply_left ..] at t
  exact t

theorem pool_nonloop (sz : Fintype.card V = 2*h) (hp : 4 ≤ h) (a : PortPair V s) :
    7*(pool V s).card ≤ 8*(good (pool V s) (reply a) (fresh {a.1} s)).card := by
  let U := (univ : Finset (PortPair V s)).erase a
  let F := fresh {a.1} s
  let S := pool V s
  have all : good S (reply a) U = S := by
    apply filter_true_of_mem
    intro w _
    exact mem_erase.mpr ⟨(w.M.ne a).symm,mem_univ _⟩
  have sub : F ⊆ U := by
    intro x m
    exact mem_erase.mpr ⟨fun e => (mem_fresh.mp m) (e.symm ▸ mem_singleton_self _),mem_univ _⟩
  have size : 7*U.card ≤ 8*F.card := by
    have k : U.card ≤ 2*h*(s*s) := by
      simpa [Fintype.card_prod,PortPair,sz] using card_le_univ U
    have l : F.card = (2*h-1)*(s*s) := by
      unfold F fresh
      rw [card_product,card_sdiff_of_subset (subset_univ _),card_singleton]
      simp [sz]
    rw [l]
    apply (Nat.mul_le_mul_left 7 k).trans
    rw [← mul_assoc,← mul_assoc 8]
    exact Nat.mul_le_mul_right _ (by omega)
  have same : ∃ c, ∀ x ∈ U, (part S (reply a) x).card = c := by
    by_cases m : U.Nonempty
    · obtain ⟨y,hy⟩ := m
      refine ⟨(part S (reply a) y).card,fun x hx => ?_⟩
      have u := (mem_erase.mp hx).1.symm
      have v := (mem_erase.mp hy).1.symm
      exact le_antisymm (pool_le u v) (pool_le v u)
    exact ⟨0,fun x hx => (m ⟨x,hx⟩).elim⟩
  obtain ⟨c,hc⟩ := same
  have left := size_good S (reply a) U hc
  rw [all] at left
  have right := size_good S (reply a) F (fun x m => hc x (sub m))
  change 7*S.card ≤ 8*(good S (reply a) F).card
  rw [left,right,← mul_assoc,← mul_assoc 8]
  exact Nat.mul_le_mul_right c size

end Spanning.Lower.Exposure
