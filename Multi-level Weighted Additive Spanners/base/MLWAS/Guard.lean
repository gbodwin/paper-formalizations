import MLWAS.RealFive
namespace MLWAS.Guarded
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C S : Finset V} {d t i j : ℕ}

/-- Read a radius as a prefix position, reversing orientation for the second endpoint. -/
def index (G : Graph V) (x : V) (d : ℕ) (z : Token V) :=
  if z.1.1 = x then position G x z else d - position G z.1.1 z

theorem at_radius (hx : x ∈ S) (p : Ready G A H) (sub : F ⊆ G.E)
    (short : Short G x y d) (hc : C ∈ A) (a : z ∈ C)
    (r : Walk G F x z i) (q : Walk G F z y j) (e : i+j=d)
    (miss : ¬Near G H x C i) :
    ∃ v ∈ reached G A S (H ∪ F) \ reached G A S H, v.1.1 = x ∧ position G x v = i := by
  obtain ⟨l,u⟩ := offset sub ((p.diam _ hc).mono p.sub) short a r q e
  refine ⟨((x,C),i-base G x C),mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_⟩,rfl,
    Nat.add_sub_of_le l⟩
  · exact mem_product.mpr ⟨mem_product.mpr ⟨hx,hc⟩,mem_range.mpr (by dsimp; omega)⟩
  · exact ⟨z,a,i,r.mono subset_union_right,by dsimp; omega⟩
  · intro h
    apply miss
    simpa [Nat.add_sub_of_le l] using (mem_filter.mp h).2

theorem witness (hx : x ∈ S) (hy : y ∈ S) (p : Ready G A H) (sub : F ⊆ G.E)
    (short : Short G x y d) (bad : ¬ ∃ k, Walk G H x y k ∧ k ≤ d+2*G.W)
    (hc : C ∈ A) (a : z ∈ C)
    (r : Walk G F x z i) (q : Walk G F z y j) (e : i+j=d) :
    ∃ v, index G x d v = i ∧ v ∈ reached G A S (H ∪ F) \ reached G A S H := by
  by_cases h : Near G H x C i
  · have ne : y ≠ x := by
      rintro rfl
      exact bad ⟨_,.nil _,Nat.zero_le _⟩
    have hn : ¬Near G H y C j := by
      rintro ⟨b,hb,l,t,hl⟩
      obtain ⟨v,hv,m,w,hm⟩ := h
      obtain ⟨k,f,hk⟩ := p.diam C hc v hv b hb
      exact bad ⟨_, (w.append f).append t.rev,by omega⟩
    obtain ⟨v,m,t,l⟩ := at_radius hy p sub short.rev hc a q.rev r.rev (by omega) hn
    exact ⟨v,by rw [index,t,ite_eq_right ne,l]; omega,m⟩
  obtain ⟨v,m,t,l⟩ := at_radius hx p sub short hc a r q e h
  exact ⟨v,by rw [index,ite_eq_left t,l],m⟩

theorem injection (hx : x ∈ S) (hy : y ∈ S) (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (bad : ¬ ∃ k, Walk G H x y k ∧ k ≤ d+2*G.W)
    {J : Edges V} {j : ℕ} (tail : Trace G z y j J) (inc : J ⊆ F)
    {i : ℕ} (pre : Walk G F x z i) (eq : i+j=d)
    (T : Finset (Token V))
    (has : ∀ v ∈ reached G A S (H ∪ F) \ reached G A S H, i ≤ index G x d v → v ∈ T) :
    (J \ H).card ≤ T.card := by
  induction tail generalizing i T with
  | nil => simp
  | @cons a b c k L tail ih =>
    have ab := inc (mem_insert_self ..)
    have pos := (G.bounds _ (sub ab)).1
    have step := ih hy short bad (subset_insert _ _ |>.trans inc) (pre.append (.edge ab))
      (by omega)
    by_cases h : s(a,b) ∈ H
    · apply le_trans _ (step T (fun v hv l => has v hv (by omega)))
      apply card_le_card
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨(mem_insert.mp he).resolve_left (by rintro rfl; contradiction),hn⟩
    obtain ⟨C,hc,ha⟩ := p.miss a b (sub ab) h
    have suf := (Trace.cons (a := a) tail).walk.mono inc
    obtain ⟨v,hv,hmem⟩ := witness hx hy p sub short bad hc ha pre suf eq
    have mem : v ∈ T := has v hmem hv.ge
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



theorem bill (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (trace : Trace G x y d F) (hx : x ∈ S) (hy : y ∈ S)
    (bad : ¬ ∃ k, Walk G H x y k ∧ k ≤ d+2*G.W) :
    (F \ H).card ≤ (reached G A S (H ∪ F) \ reached G A S H).card :=
  injection hx hy p sub short bad trace Subset.rfl (.nil _) (by simp) _ (fun _ h _ => h)

def guarded (G : Graph V) (A : Family V) (S : Finset V) (H F : Edges V) (x y : V) (d : ℕ) :=
  if (F \ H).card ≤ (reached G A S (H ∪ F) \ reached G A S H).card then
    buy G A H F x y d else H

def Progress (G : Graph V) (A : Family V) (S : Finset V) (H K : Edges V) :=
  H ⊆ K ∧ Ready G A K ∧
    K.card + (reached G A S H).card ≤ H.card + (reached G A S K).card

theorem checked (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (trace : Trace G x y d F) (hx : x ∈ S) (hy : y ∈ S) :
    Progress G A S H (guarded G A S H F x y d) ∧
      Covers G (guarded G A S H F x y d) (2*G.W) x y := by
  unfold guarded
  split
  next g =>
    obtain ⟨⟨inc,ok,_⟩,cover⟩ := bought p sub short trace hx hy
    refine ⟨⟨inc,ok,?_⟩,cover⟩
    unfold buy
    split
    · have e := card_sdiff_add_card_eq_card
        (reached_mono (G := G) (A := A) (S := S) (subset_union_left (s₁ := H) (s₂ := F)))
      have f := card_sdiff_add_card F H
      rw [union_comm] at f
      omega
    exact le_rfl
  next g =>
    refine ⟨⟨Subset.rfl,p,le_rfl⟩,?_⟩
    intro k q
    have hgood : ∃ j, Walk G H x y j ∧ j ≤ d+2*G.W := by
      by_contra bad
      exact g (bill p sub short trace hx hy bad)
    obtain ⟨j,r,hj⟩ := hgood
    exact ⟨_,r,hj.trans (Nat.add_le_add_right (short k q) _)⟩

end
end MLWAS.Guarded
