import Spanning.CloudTransport

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [DecidableEq V] {s h : ℕ} {H : Pins V s}
    {a b p r t : PortPair V s} {A : Finset V}

theorem rename_fresh (hr : r.1 ∉ A) (ht : t.1 ∉ A) :
    ∃ (π : Equiv.Perm (PortPair V s)) (ρ : Equiv.Perm V),
    π r = t ∧ (∀ x, x.1 ∈ A → π x = x) ∧ ∀ x, (π x).1 = ρ x.1 := by
  let ρ := Equiv.swap r.1 t.1
  let e : Equiv.Perm (PortPair V s) := Equiv.prodCongr ρ (Equiv.refl _)
  have et : (e r).1 = t.1 := Equiv.swap_apply_left ..
  refine ⟨e.trans (Equiv.swap (e r) t),ρ,Equiv.swap_apply_left ..,?_,?_⟩
  · intro x hx
    have ex : e x = x := Prod.ext
      (Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hr) (ne_of_mem_of_not_mem hx ht)) rfl
    have hn : x.1 ≠ t.1 := ne_of_mem_of_not_mem hx ht
    rw [Equiv.trans_apply,ex]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun k => hn ((congrArg Prod.fst k).trans et)) (fun k => hn (congrArg Prod.fst k))
  · intro x
    change (Equiv.swap (e r) t (e x)).1 = (e x).1
    rw [Equiv.swap_apply_def]
    split_ifs with u v
    · rw [u,et]
    · rw [v,et]
    · rfl

variable [Fintype V]

theorem fiber_le (ab : (a,b) ∈ H) (cover : Covers H A) (hp : p.1 ∈ A)
    (hr : r.1 ∉ A) (ht : t.1 ∉ A) (i : Bool) :
    (part (cloud H a b h i) (reply p) r).card ≤ (part (cloud H a b h i) (reply p) t).card := by
  obtain ⟨π,ρ,u,v,z⟩ := rename_fresh hr ht
  refine card_le_card_of_injOn (transport π ρ) ?_ (transport_inj π ρ).injOn
  intro w m
  obtain ⟨hw,e⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨transport_mem ab hw π ρ (fun x l => v x (cover x l))
    (fun x => by rw [z,ρ.symm_apply_apply]),?_⟩
  have q := w.M.move_pair π p
  unfold reply at e
  rw [v p hp,e,u] at q
  exact q

def fresh (A : Finset V) (s : ℕ) : Finset (PortPair V s) := (univ \ A) ×ˢ univ

theorem mem_fresh : r ∈ fresh A s ↔ r.1 ∉ A := by simp [fresh]

theorem uniform (ab : (a,b) ∈ H) (cover : Covers H A) (hp : p.1 ∈ A)
    (h : ℕ) (i : Bool) :
    ∃ c, ∀ r ∈ fresh A s, (part (cloud H a b h i) (reply p) r).card = c := by
  by_cases e : (fresh A s).Nonempty
  · obtain ⟨t,ht⟩ := e
    refine ⟨(part (cloud H a b h i) (reply p) t).card,fun r hr => ?_⟩
    exact le_antisymm (fiber_le ab cover hp (mem_fresh.mp hr) (mem_fresh.mp ht) i)
      (fiber_le ab cover hp (mem_fresh.mp ht) (mem_fresh.mp hr) i)
  exact ⟨0,fun _ m => (e ⟨_,m⟩).elim⟩

end Spanning.Lower.Exposure
