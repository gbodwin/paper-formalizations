import MLWAS
namespace MLWAS.Sketch
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F : Edges V} {x y z : V} {A : Family V} {d : ℕ}

/-- Clusters incident to the selected path's edges. This can only undercount
    the touched clusters for an empty path. -/
def met (A : Family V) (F : Edges V) :=
  A.filter fun C => ∃ a ∈ C, ∃ b, s(a,b) ∈ F

theorem slots_le (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    {J : Edges V} {j : ℕ} (tail : Trace G z y j J) (inc : J ⊆ F)
    {i : ℕ} (pre : Walk G F x z i) (eq : i+j=d)
    (T : Finset (Finset V × ℕ))
    (has : ∀ v ∈ met A F ×ˢ range (2*G.W+1), i ≤ base G x v.1 + v.2 → v ∈ T) :
    (J \ H).card ≤ T.card := by
  induction tail generalizing i T with
  | nil => simp
  | @cons a b c k L tail ih =>
    have ab := inc (mem_insert_self ..)
    have pos := (G.bounds _ (sub ab)).1
    have step := ih short (subset_insert _ _ |>.trans inc) (pre.append (.edge ab))
      (by omega)
    by_cases h : s(a,b) ∈ H
    · apply le_trans _ (step T (fun v hv l => has v hv (by omega)))
      apply card_le_card
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨(mem_insert.mp he).resolve_left (by rintro rfl; contradiction),hn⟩
    obtain ⟨C,hc,ha⟩ := p.miss a b (sub ab) h
    have suf := (Trace.cons (a := a) tail).walk.mono inc
    have hu : C ∈ met A F := mem_filter.mpr ⟨hc,a,ha,b,ab⟩
    obtain ⟨l,r⟩ := offset sub ((p.diam _ hc).mono p.sub) short ha pre suf eq
    let v : Finset V × ℕ := (C,i-base G x C)
    have hv : base G x v.1 + v.2 = i := Nat.add_sub_of_le l
    have mem : v ∈ T := has v (mem_product.mpr ⟨hu,mem_range.mpr (by dsimp [v]; omega)⟩) hv.ge
    have le := step (T.erase v) (by
      intro w hw hpos
      refine mem_erase.mpr ⟨?_,has w hw (by omega)⟩
      rintro rfl
      omega)
    have bound : (insert s(a,b) L \ H) ⊆ insert s(a,b) (L \ H) := by
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      exact mem_insert.mpr ((mem_insert.mp he).imp_right fun he => mem_sdiff.mpr ⟨he,hn⟩)
    apply (card_le_card bound).trans
    apply (card_insert_le ..).trans
    rw [card_erase_of_mem mem] at le
    have := card_pos.mpr ⟨_,mem⟩
    omega


theorem line194 (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (trace : Trace G x y d F) :
    (F \ H).card ≤ (met A F).card * (2*G.W+1) := by
  have b := slots_le p sub short trace Subset.rfl (.nil _) (by simp)
    (met A F ×ˢ range (2*G.W+1)) (fun _ hv _ => hv)
  simpa only [card_product,card_range] using b
end
end MLWAS.Sketch
