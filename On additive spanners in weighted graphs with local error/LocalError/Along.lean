import LocalError.LightTheorems

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s i j t a b x : V}
    {H K : Finset (Sym2 V)} {W ε : ℝ}

def Along (N : Network V) {s t : V} (p : N.G.Walk s t) (a : V) :=
  ∃ (l : N.G.Walk s a) (r : N.G.Walk a t), p = l.append r

theorem alongCount (p : N.G.Walk s t) (hs : N.Short p) (H : Finset (Sym2 V)) :
    ∃ A : Finset V, missing H p + 1 ≤ A.card ∧ ∀ a ∈ A, N.Along p a := by
  induction p with
  | nil => exact ⟨{_},by simp,fun a ha => by rw [mem_singleton.mp ha]; exact ⟨.nil,.nil,rfl⟩⟩
  | @cons s v t h p ih =>
    have ht : N.Short p := fun q => by simpa using hs (.cons h q)
    obtain ⟨A,hA,ha⟩ := ih ht
    have hn : s ∉ A := by
      intro hm
      obtain ⟨l,r,hp⟩ := ha s hm
      have hb := hs r
      rw [cost_cons,hp,cost_append] at hb
      linarith [N.pos s(s,v),cost_nonneg l]
    refine ⟨insert s A,?_,?_⟩
    · rw [card_insert_of_notMem hn]
      by_cases he : s(s,v) ∈ H
      · simpa [missing,he] using hA.trans (Nat.le_succ _)
      · simpa [missing,he] using Nat.succ_le_succ hA
    intro a hmem
    rcases mem_insert.mp hmem with rfl | hmem
    · exact ⟨.nil,_,rfl⟩
    obtain ⟨l,r,eq⟩ := ha a hmem
    exact ⟨.cons h l,r,by rw [eq,Walk.cons_append]⟩

omit [DecidableEq V] in
theorem alongTriple (l : N.G.Walk s i) (p : N.G.Walk i j) (r : N.G.Walk j t)
    (hs : N.Short (l.append (p.append r)))
    (hl : Uses H l) (hp : Uses K p) (hr : Uses H r) (inc : H ⊆ K)
    (ha : N.Along l a) (hx : N.Attached H p x W) (hb : N.Along r b)
    (bad : ¬N.Route H s t (N.cost (l.append (p.append r)) + (2+ε)*W)) :
    N.Close K a x (2*W) ∧ N.Close K b x (2*W) ∧
      (N.Drop H K a x (ε*W/2) ∨ N.Drop H K b x (ε*W/2)) := by
  obtain ⟨f,g,rfl⟩ := ha
  obtain ⟨y,h,z,rfl,ax,ex,wx⟩ := hx
  obtain ⟨c,d,rfl⟩ := hb
  obtain ⟨hf,hg⟩ := (uses_append _ _).mp hl
  obtain ⟨hh,hz⟩ := (uses_append _ _).mp hp
  obtain ⟨hc,hd⟩ := (uses_append _ _).mp hr
  let U : N.Stage H K s a y b t a x b 0 W :=
    { l := f, p := g.append h, q := z.append c, r := d
      short := by simpa only [Walk.append_assoc] using hs
      left := hf, right := hd, inc := inc
      midL := (uses_append _ _).mpr ⟨hg.mono inc,hh⟩
      midR := (uses_append _ _).mpr ⟨hz,hc.mono inc⟩
      first := refl _, last := refl _, middle := (step ax ex).weaken wx }
  apply U.lemma2
  simpa only [Stage.length,U,cost_append,add_assoc] using bad

end LocalError.Network
