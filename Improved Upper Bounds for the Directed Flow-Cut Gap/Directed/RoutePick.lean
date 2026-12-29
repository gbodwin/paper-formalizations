import Directed.RouteTrace
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

def pick (G : V → V → Prop) [DecidableRel G] (a b : V) (f : V × V → ℚ) :=
  (Program.best (support G a f) ((univ.erase a).erase b) (fun _ => (1:ℚ)) a b).getD []

theorem picked (h : Fund G U a b f R) (r : 0 < R) :
    let l := pick G a b f
    l.Nodup ∧ Can G l.toFinset a b ∧ l.toFinset ⊆ U ∧
      (∀ e ∈ links b l, 0 < f e) ∧ (l.headD b = a ∨ G a (l.headD b)) := by
  let S := (univ.erase a).erase b
  let H := support G a f
  have q : Can H S a b := by
    apply ((connects h r).trim).mono
    simp [S]
  let u := fun _ : V => (1:ℚ)
  obtain ⟨l,e,_⟩ := Program.best_min (u:=u) (fun _ => zero_le_one) (Subset.refl S) q
  obtain ⟨p,m⟩ := Program.dp_path e
  have sub : l.toFinset ⊆ S := fun i hi => m i (List.mem_toFinset.mp hi)
  have raw : Can H l.toFinset a b := p.can (fun i hi => List.mem_toFinset.mpr hi)
  obtain ⟨t,z,y⟩ := Program.best_min (u:=u) (fun _ => zero_le_one) sub raw
  rw [e] at z
  cases Option.some.inj z
  have bound : l.length ≤ l.toFinset.card := by
    simpa [Program.len,u] using y
  have nd : l.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m:=(l : Multiset V))).mp (le_antisymm (List.toFinset_card_le _) bound)
  obtain ⟨g,v,c,d,_⟩ := trace h p
    (fun i => (mem_erase.mp (mem_erase.mp (m a i)).2).1 rfl)
    (fun i => (mem_erase.mp (m b i)).1 rfl)
  have ep : pick G a b f = l := congrArg (fun o => o.getD []) e
  rw [ep]
  exact ⟨nd,g.can (fun i hi => List.mem_toFinset.mpr hi),fun i hi => v i (List.mem_toFinset.mp hi),
    c,d rfl⟩
end Directed.Routes
