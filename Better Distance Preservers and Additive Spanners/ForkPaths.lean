import ForkGraph
namespace Better.Fork
open Finset Branch
variable {k : ℕ}

theorem short_three (i : Fin k) : Short (arcs (graph k)) x (y i) 3 := by
  intro n r
  by_contra! h
  interval_cases n
  · exact Sum.inl_ne_inr (r.first.symm.trans r.last)
  · have adj := mem_arcs.mp (r.step 0 (by decide))
    rw [r.first,r.last] at adj
    rcases adj with e|e <;> cases e
  · have u := mem_arcs.mp (r.step 0 (by decide))
    have v := mem_arcs.mp (r.step 1 (by decide))
    rw [r.first] at u
    rw [r.last] at v
    cases hq : r.atV 1 with
    | inl b => rw [hq] at u;exact u
    | inr z => rcases z with ⟨c,j⟩;rw [hq] at v;exact v

def via (j i : Fin k) : Route (arcs (graph k)) (arcs (graph k)) (x,y i) where
  n := 3
  w := ⟨fun t => match t with
        | 0 => x
        | 1 => a j
        | 2 => w
        | _ => y i,
    rfl,rfl,by
      intro t ht
      apply mem_arcs.mpr
      interval_cases t
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl⟩
  sh := short_three i

def route (ρ : Scheme (graph k)) (f : Fin k → Fin k) : Scheme (graph k)
  | (.inl false,.inr (true,i)) => via (f i) i
  | p => ρ p

theorem used (ρ : Scheme (graph k)) (f : Fin k → Fin k) (j : Fin k) :
    (a j,w) ∈ directed (route ρ f) (demands k) ↔ ∃ i, f i = j := by
  let π := route ρ f
  have direct (b c : Bool) (i : Fin k) (h : b = true ∨ c = false)
      (u : uses π (.inl b,.inr (c,i)) (a j,w)) : False := by
    let Q : Arcs (Node k) := {(.inl b,.inr (c,i))}
    have eq := on_neighbors π Q (by
      intro p hq
      obtain rfl := mem_singleton.mp hq
      exact h)
    have m : (a j,w) ∈ directed π Q := (mem π Q).mpr ⟨_,mem_singleton_self _,u⟩
    rw [eq] at m
    simp [Q,a] at m
  rw [mem]
  constructor
  · rintro ⟨⟨u,v⟩,m,z⟩
    obtain ⟨s,t⟩ := mem_product.mp m
    obtain ⟨⟨c,i⟩,_,hv⟩ := mem_image.mp t
    change Sum.inr (c,i) = v at hv
    subst v
    change u ∈ sources k at s
    simp only [sources,mem_insert,mem_singleton] at s
    rcases s with rfl|rfl
    · cases c
      · exact (direct false false i (Or.inr rfl) z).elim
      obtain ⟨l,hl,e⟩ := z
      change l < 3 at hl
      change ((via (f i) i).w.atV l,(via (f i) i).w.atV (l+1)) = (a j,w) at e
      interval_cases l
      · exact False.elim (Sum.inl_ne_inr (congrArg Prod.fst e))
      · exact ⟨i,congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst e))⟩
      · exact False.elim (Sum.inl_ne_inr (congrArg Prod.fst e))
    · exact (direct true c i (Or.inl rfl) z).elim
  rintro ⟨i,rfl⟩
  exact ⟨_,across false true i,1,show 1 < 3 by decide,rfl⟩
end Better.Fork
