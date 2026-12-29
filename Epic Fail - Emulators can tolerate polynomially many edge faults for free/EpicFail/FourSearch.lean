import EpicFail.Splice
import EpicFail.Boundary
namespace EpicFail.Search.Segments
open EpicFail.Odd EpicFail.Cover
variable {V : Type*} [LinearOrder V] {J F : Edges V} {xs : List V}
  {u v : V} {l : List V} {e : Sym2 V} {t k d : ℕ} {L : List (Sym2 V)}

/-- The two orientations in the printed four-search rule. -/
def raw (G : Edges V) (xs : List V) (u v : V) (k : ℕ) (e : Sym2 V) :=
  let (x,y) := ends e
  orient G xs u v x y k <|> orient G xs u v y x k

/-- The only change is to skip a direct edge as the single exception. -/
def candidate (G : Edges V) (xs : List V) (u v : V) (k : ℕ) (e : Sym2 V) :=
  if e = s(u,v) then none else raw G xs u v k e

theorem raw_hit (full : ∀ z, z ∈ xs) (pass : search (J \ F) xs u v t = none)
    (sub : F ⊆ J) (hit : e ∈ F) (le : k ≤ t)
    (ok : raw (J \ F) xs u v k e = some l) :
    Path J u v l ∧ used u l ∩ F = {e} ∧ (2 ≤ l.length ↔ e ≠ s(u,v)) ∧ l.length ≤ k := by
  have a := endpoints_ok e
  have b := Sym2.eq_swap.trans a
  unfold raw at ok
  dsimp only at ok
  rcases (Option.orElse_eq_some ..).mp ok with f|⟨_,f⟩
  · rw [← a]
    exact oriented_hit full pass sub (a.symm ▸ hit) le f
  · rw [← b]
    exact oriented_hit full pass sub (b.symm ▸ hit) le f

theorem detects (full : ∀ z, z ∈ xs) (p : Path J u v l)
    (lo : 2 ≤ l.length) (hi : l.length ≤ k) (h : e ∈ used u l ∩ F)
    (few : (used u l ∩ F).card ≤ 1) :
    candidate (J \ F) xs u v k e ≠ none := by
  obtain ⟨mem,hf⟩ := Finset.mem_inter.mp h
  have ne : e ≠ s(u,v) := fun eq => p.no_direct lo (eq ▸ mem)
  obtain ⟨a,b,y,rfl,eq⟩ := split_at (List.mem_toFinset.mp mem)
  obtain ⟨r,s⟩ := split p rfl (eq.symm ▸ hf) few
  have g := take_segments full r s (show a.length+1+b.length ≤ k by simp at hi; omega)
  simp only [candidate,ne,↓reduceIte,raw]
  intro none
  obtain ⟨f,bk⟩ := (Option.orElse_eq_none ..).mp none
  rcases Sym2.eq_iff.mp (eq.trans (endpoints_ok e).symm) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact g (by rw [h₁,h₂]; exact f)
  · exact g (by rw [h₁,h₂]; exact bk)

/-- Lemma 7.1 using the four BFS segment searches in G minus F. -/
def four (J : Edges V) (xs : List V) (u v : V) (t k : ℕ) (L : List (Sym2 V)) :
    Option (List V × ℕ) :=
  let G := J \ L.toFinset
  match search G xs u v t with
  | some a => some (a,1)
  | none => (L.findSome? (candidate G xs u v k)).map fun a => (a,2)

theorem witness (full : ∀ z, z ∈ xs) (sub : L.toFinset ⊆ J) (le : k ≤ t)
    (res : four J xs u v t k L = some (l,d)) :
    Path J u v l ∧ Request J u v t k (used u l) d ∧ (used u l ∩ L.toFinset).card < d := by
  unfold four at res
  dsimp only at res
  cases h : search (J \ L.toFinset) xs u v t with
  | some a =>
    simp only [h,Option.some.injEq,Prod.mk.injEq] at res
    obtain ⟨rfl,rfl⟩ := res
    obtain ⟨p,len⟩ := sound full h
    have r : Path J u v a := p.change (p.sub.trans Finset.sdiff_subset)
    have dis : Disjoint (used u a) L.toFinset :=
      Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (p.sub hx)).2
    exact ⟨r,⟨a,r,rfl,.inl ⟨rfl,len⟩⟩,by simp [Finset.disjoint_iff_inter_eq_empty.mp dis]⟩
  | none =>
    rw [h] at res
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp res
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨b,e,c,eq,ok,_⟩ := List.findSome?_eq_some_iff.mp ha
    have hf : e ∈ L.toFinset := by rw [eq]; simp
    unfold candidate at ok
    split at ok
    · contradiction
    next ne =>
      obtain ⟨r,bad,iff,hi⟩ := raw_hit full h sub hf le ok
      exact ⟨r,⟨a,r,rfl,.inr ⟨rfl,iff.mpr ne,hi⟩⟩,by simp [bad]⟩

theorem yes (full : ∀ z, z ∈ xs) (le : k ≤ t)
    (res : four J xs u v t k L = none) : Feasible (Request J u v t k) L.toFinset := by
  unfold four at res
  dsimp only at res
  cases h : search (J \ L.toFinset) xs u v t with
  | some a => simp [h] at res
  | none =>
    rw [h] at res
    have no := List.findSome?_eq_none_iff.mp (Option.map_eq_none_iff.mp res)
    rintro P d ⟨l,p,rfl,hd⟩
    have one : 1 ≤ (used u l ∩ L.toFinset).card := by
      by_contra! bad
      have zero := Finset.card_eq_zero.mp (by omega : (used u l ∩ L.toFinset).card = 0)
      refine absent full h (p.change ?_) (by omega)
      exact fun _ he => Finset.mem_sdiff.mpr ⟨p.sub he,
        Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr zero) he⟩
    rcases hd with ⟨rfl,_⟩|⟨rfl,lo,hi⟩
    · exact one
    by_contra! few
    obtain ⟨e,he⟩ := Finset.card_pos.mp one
    exact detects full p lo hi he (by omega)
      (no e (List.mem_toFinset.mp (Finset.mem_inter.mp he).2))

theorem correct (full : ∀ z, z ∈ xs) (sub : L.toFinset ⊆ J) (le : k ≤ t) :
    four J xs u v t k L = none ↔ Feasible (Request J u v t k) L.toFinset := by
  refine ⟨yes full le,fun h => ?_⟩
  cases g : four J xs u v t k L with
  | none => rfl
  | some z =>
    obtain ⟨a,d⟩ := z
    obtain ⟨_,r,bad⟩ := witness full sub le g
    exact (bad.not_ge (h _ _ r)).elim

theorem same_verdict (full : ∀ z, z ∈ xs) (sub : L.toFinset ⊆ J) (ne : u ≠ v)
    (le : k ≤ t) : four J xs u v t k L = none ↔ test J xs u v t k L = none := by
  rw [correct full sub le]
  refine ⟨fun h => ?_,Search.yes full le⟩
  cases g : test J xs u v t k L with
  | none => rfl
  | some z =>
    obtain ⟨a,d⟩ := z
    obtain ⟨_,r,bad⟩ := Search.witness full ne g
    exact (bad.not_ge (h _ _ r)).elim

theorem direct_example :
    let J : Edges Bool := {s(false,true)}
    let L := [s(false,true)]
    search (J \ L.toFinset) [false,true] false true 3 = none ∧
    raw (J \ L.toFinset) [false,true] false true 2 s(false,true) = some [true] ∧
    four J [false,true] false true 3 2 L = none ∧
    Feasible (Request J false true 3 2) L.toFinset :=
  ⟨by decide,by decide,by decide,Search.adjacent.2.2⟩

end EpicFail.Search.Segments
