import VFTEmulators.FanCount
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

section
variable {D : Type} [DecidableEq D] {G L : Graph D} {b c : D}
abbrev len (G : Graph D) := dist G unitW ∅
theorem rotate {e : Sym2 D} (sub : G ⊆ insert e L) {n : ℝ≥0∞}
    (path : Route G unitW ∅ b c n) : len L b c ≤ n ∨
    ∃ i j, s(i,j) = e ∧ len L b i + (1 + len L j c) ≤ n := by
  induction path with
  | nil => left;exact (self _ _ (notMem_empty _)).le
  | @cons d f g val _ a _ ih =>
    change _ ∨ ∃ i j, _ ∧ _ ≤ 1 + val
    rcases mem_insert.mp (sub a.2) with hit|old
    · rcases ih with h|⟨i,j,eq,h⟩
      · exact .inr ⟨d,f,hit,by simpa [len,self _ _ (notMem_empty _)] using add_le_add (le_refl (1 : ℝ≥0∞)) h⟩
      have s : 1 + len L j g ≤ val := le_add_self.trans h
      rcases Sym2.eq_iff.mp (eq.trans hit.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inr ⟨i,j,hit,by rw [show len L i i = 0 from self _ _ (notMem_empty _),zero_add]
                               exact s.trans le_add_self⟩
      exact .inl (le_add_self.trans (s.trans le_add_self))
    have near : len L d f ≤ 1 := edge unitW (notMem_empty _) (notMem_empty _) ⟨a.1,old⟩
    rcases ih with h|⟨i,j,eq,h⟩
    · exact .inl ((tri ..).trans (add_le_add near h))
    refine .inr ⟨i,j,eq,?_⟩
    apply le_trans _ (add_le_add (le_refl (1 : ℝ≥0∞)) h)
    rw [← add_assoc (1 : ℝ≥0∞) (len L f i)]
    exact add_le_add ((tri ..).trans (add_le_add near le_rfl)) le_rfl

theorem safeAdd {i j : D} (adj : Adj L b c) (sub : G ⊆ insert s(i,j) (L.erase s(b,c)))
    (far : 5 < len (L.erase s(b,c)) b c) (outside : 5 < len L i j) : 5 < len G b c := by
  by_contra! low
  obtain ⟨n,eq,path⟩ := attained (fun _ _ _ => unit_nat) (low.trans_lt (by norm_num))
  unfold len at low;rw [eq] at low
  rcases rotate sub path with h|⟨l,k,g,h⟩
  · exact far.not_ge (h.trans low)
  have rev (d f : D) : len L d f = len L f d := reverse_cost (fun _ _ => rfl) L _ _
  have near : len L b c ≤ 1 := edge unitW (notMem_empty _) (notMem_empty _) adj
  have bound : len L l k ≤ 5 := by
    apply le_trans _ (h.trans low)
    apply (tri L unitW ∅ l b k).trans
    apply add_le_add
    · rw [← show len L l b = dist L unitW ∅ l b from rfl,rev]
      exact antitone (erase_subset ..) .. 
    apply (tri L unitW ∅ b c k).trans
    apply add_le_add near
    rw [← show len L c k = dist L unitW ∅ c k from rfl,rev]
    exact antitone (erase_subset ..) ..
  rcases Sym2.eq_iff.mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact outside.not_ge bound
  exact outside.not_ge ((rev ..).le.trans bound)
end

end
end VFTEmulators.Gadget
