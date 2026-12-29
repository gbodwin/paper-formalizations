import VFTEmulators.UnionLinks
namespace VFTEmulators.Online.Union
open Finset
noncomputable section
variable {s m d : ℕ}

theorem counter_equal (w : Trial s m d) (j : Fin s) (r : Job m) (x y : Node m) :
    (joined s m).counter (history w) (j,r) ((j,x),(j,y)) =
    (plan m).counter (part w j) r (x,y) := by
  classical
  unfold Schedule.counter
  have inj : Function.Injective (Prod.mk j : Job m → Task s m) := by
    intro p q e
    exact (Prod.mk.inj e).2
  rw [← card_image_of_injective _ inj]
  apply congrArg Finset.card
  ext p
  obtain ⟨l,i⟩ := p
  rw [mem_filter,psi_iff,mem_image]
  constructor
  · rintro ⟨hi,eq,_,ok⟩
    subst l
    exact ⟨i,mem_filter.mpr ⟨(earlier_iff w).mp hi,ok⟩,rfl⟩
  rintro ⟨k,h,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨hk,hp⟩ := mem_filter.mp h
  exact ⟨(earlier_iff w).mpr hk,rfl,rfl,hp⟩

theorem mass_equal (w : Trial s m d) (j : Fin s) (r : Job m) :
    (joined s m).mass (history w) (j,r) = (plan m).mass (part w j) r := by
  classical
  let f : Node m × Node m → Vertex s m × Vertex s m := fun p => ((j,p.1),(j,p.2))
  have e : (joined s m).psi (history w) (j,r) = ((plan m).psi (part w j) r).image f := by
    ext p
    obtain ⟨⟨k,x⟩,⟨l,y⟩⟩ := p
    rw [psi_iff,mem_image]
    constructor
    · rintro ⟨rfl,rfl,h⟩
      exact ⟨(x,y),h,rfl⟩
    rintro ⟨⟨xx,yy⟩,h,eq⟩
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := eq
    exact ⟨rfl,rfl,h⟩
  have inj : Function.Injective f := by
    intro p q h
    simpa [f,Prod.ext_iff] using h
  unfold Schedule.mass
  rw [e,sum_image inj.injOn]
  exact sum_congr rfl fun p _ => counter_equal w j r p.1 p.2

theorem event_iff (w : Trial s m d) (A : ℕ) :
    (joined s m).Good (history w) A ↔
      cut w ∈ Priority.lifts (Priority.allPass s m d A) := by
  rw [Priority.lifts_iff]
  constructor
  · intro h j r tk
    exact (mass_equal w j r).ge.trans (h (j,r) tk)
  · rintro h ⟨j,r⟩ tk
    exact (mass_equal w j r).le.trans (h j r tk)

end
end VFTEmulators.Online.Union
