import Unlayered.Quiet
namespace Unlayered.Product.Config.MoveCosts
open Grid SimpleGraph
noncomputable section
variable {C : Config} {a b c : C.Demand} {gap : ℕ} (M : C.MoveCosts a gap)
  {u v : C.Node} {i j : ℕ} {A B F : C.Record}

theorem charge (hu : C.Mark u) (hv : C.Mark v) (hd : (gap : ℝ) ≤ M.delta u v A) :
    (gap : ℝ)/2 ≤ M.debit u v A := by
  obtain ⟨o,s,rfl,hs⟩ := hu
  obtain ⟨o',t,rfl,ht⟩ := hv
  unfold debit
  have hh : 2*(M.Φ (C.inside o' t)-M.Φ (C.inside o s)) ≤ gap := M.span s t hs ht
  linarith only [hd,hh]

theorem different (hu : C.Mark u) (hs : ¬ C.Same a b) (hi : i < len C.ho b)
    (h : C.InCopyWalk u (C.stop b i) A) (hl : B.length = C.m+1) :
    (gap : ℝ)/2 ≤ M.debit u (C.port b (i+1)) (A++B) := by
  apply M.charge hu (C.port_mark ..)
  obtain ⟨o,s,t,p,rfl,he,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he.symm)
  have hg : M.D (C.port b (i+1)) - M.D (C.inside (C.loc b i) s) =
      C.gain a M.sep.outer b := M.sep.delta b i hi
  rw [delta,hg,List.length_append,List.length_map,Walk.length_edges,hl,
    Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact M.diff b hs s (C.mark_inside hu) p

theorem reverse (hv : C.Mark v) (hi : i < len C.ho b)
    (h : C.Internal (C.stop b i) v B) (hl : A.length = C.m+1) :
    (gap : ℝ)/2 ≤ M.debit (C.port b (i+1)) v (A++B) := by
  apply M.charge (C.port_mark ..) hv
  obtain ⟨o,ho,⟨t,rfl⟩,_⟩ := h
  have he := C.copy_unique ho (C.in_copy (C.loc b i) (C.output b))
  subst o
  have hg : M.D (C.port b (i+1)) - M.D (C.inside (C.loc b i) t) =
      C.gain a M.sep.outer b := M.sep.delta b i hi
  rw [delta,List.length_append,hl,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [M.back b B.length,hg]

theorem zigzag (hi : i < len C.ho b) (hj : j < len C.ho c)
    (h : C.Internal (C.stop b i) (C.stop c j) B) (hl : A.length = C.m+1) (hf : F.length = C.m+1) :
    (gap : ℝ)/2 ≤ M.debit (C.port b (i+1)) (C.port c (j+1)) (A++(B++F)) := by
  apply M.charge (C.port_mark ..) (C.port_mark ..)
  obtain ⟨o,ho,ho',_⟩ := h
  have he := (C.copy_unique ho (C.in_copy (C.loc b i) (C.output b))).symm.trans
    (C.copy_unique ho' (C.in_copy (C.loc c j) (C.output c)))
  have hg : M.D (C.port b (i+1)) - M.sep.D (C.loc b i) =
      C.gain a M.sep.outer b := M.sep.delta b i hi
  have hg' : M.D (C.port c (j+1)) - M.sep.D (C.loc c j) =
      C.gain a M.sep.outer c := M.sep.delta c j hj
  rw [he] at hg
  simp only [delta,List.length_append,hl,hf,Nat.cast_add,Nat.cast_one]
  linarith only [M.zig b c B.length,hg,hg']

end
end Unlayered.Product.Config.MoveCosts
