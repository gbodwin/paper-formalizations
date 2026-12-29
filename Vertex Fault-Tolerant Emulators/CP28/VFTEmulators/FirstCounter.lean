import VFTEmulators.OnlineDispersion
namespace VFTEmulators.Chrono
open Finset VFTEmulators.Inter Live Length
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] {k d f b : ℕ}
  {X : Input V} {hd : 0 < d} {t : Length.Tape V d k}
  {D : View B (span X f b hd t) k} {e : Sym2 B}

theorem mass_one (τ : ℕ) (he : e ∈ D.G) : mass D τ 0 e = 0 := by
  have h := Length.input X f b hd t (D.inc e he)
  apply sum_eq_zero
  intro uv m
  obtain ⟨_,p,hp⟩ := mem_filter.mp m
  rw [fresh,now D τ he] at hp
  obtain ⟨_,⟨⟨_,_,alt⟩,_⟩,ep,top⟩ := mem_filter.mp hp
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (alternating_info alt).1
  obtain rfl := List.mem_singleton.mp top.1
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨l,len⟩ ml
  obtain ⟨_,head,last,path,_⟩ := mem_filter.mp ml
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro h;simp [h] at len)
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by simpa using len)
  obtain ⟨u,v⟩ := uv
  change [x,y].head? = some u at head
  change [x,y].getLast? = some v at last
  simp at head last
  subst u v
  have old := (List.isChain_cons_cons.mp path).1.2
  have eq := ends_one ep
  rw [← eq] at old
  exact (lt_irrefl _ (((viewAt X f b hd t h).1 _).mp old).2)
end
end VFTEmulators.Chrono
