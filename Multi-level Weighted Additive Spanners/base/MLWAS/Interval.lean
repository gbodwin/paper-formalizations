import MLWAS.CountWalk
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

theorem triple (p : Count G H x y d (a+3)) :
    ∃ u v z i j t b c, Count G H x u i b ∧ Count G H u z j c ∧
      Count G H z y t a ∧ b+c=3 ∧ i+j+t=d ∧
      s(u,v) ∈ G.E ∧ s(u,v) ∉ H ∧ G.w s(u,v) < i ∧ G.w s(u,v) ≤ j := by
  obtain ⟨r,s,l,m,w,e,f,p,h⟩ := split_first (a := a+2) p
  obtain ⟨r',s',l',m',w',e',f',p,h'⟩ := split_first (a := a+1) p
  obtain ⟨r'',s'',l'',m'',w'',e'',f'',p,h''⟩ := split_first p
  have left := (((w.append (.edge e)).append w').append (.edge e'))
  have last := Count.edge (H := H) e''
  have t := nonneg Subset.rfl w.walk
  have t' := nonneg Subset.rfl w'.walk
  have t'' := nonneg Subset.rfl w''.walk
  have pos := (G.bounds _ e).1
  by_cases hy : G.w s(r',s') ≤ G.w s(r'',s'')
  · refine ⟨s',r',s'',_,_,_,_,_,left,w''.append last,p,by simp [fee,f,f',f''],by linarith,
      by rwa [Sym2.eq_swap],by rwa [Sym2.eq_swap],?_,?_⟩ <;>
      rw [Sym2.eq_swap (a := s') (b := r')] <;> linarith
  · exact ⟨r'',s'',s'',_,_,_,_,_,left.append w'',last,p,by simp [fee,f,f',f''],by linarith,
      e'',f'',by linarith,le_rfl⟩

end
end MLWAS.Continuous.Pack

