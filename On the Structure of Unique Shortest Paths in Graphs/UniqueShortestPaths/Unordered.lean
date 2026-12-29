import UniqueShortestPaths.Directed

/-! §4.3. Compare path sets modulo independent reversal. On each
geometric edge the two incident faces may use opposite directions.
No global orientation is needed for the forward implication. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical
variable {I U V : Type*}

def saturate (A : Set (Path V)) := {p | p ∈ A ∨ p.reverse ∈ A}

@[simp] theorem saturate_reverse (A : Set (Path V)) (p : Path V) :
    p.reverse ∈ saturate A ↔ p ∈ saturate A := by simp [saturate,or_comm]

theorem saturate_range (P : I → Path V) : saturate (Set.range P) = Set.range (both P) := by
  ext p
  constructor
  · rintro (⟨i,rfl⟩|⟨i,h⟩)
    · exact ⟨(false,i),rfl⟩
    exact ⟨(true,i),by simp [both,h]⟩
  rintro ⟨⟨_|_,i⟩,rfl⟩
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨i,by simp [both]⟩

/-- Allow changing representatives at every step. Splitting consumes both representatives of the same underlying path. -/
inductive USubsystem (S : Set (Path V)) : Set (Path V) → Prop
  | refl : USubsystem S S
  | choose {A B : Set (Path V)} : USubsystem S A → B ⊆ saturate A → USubsystem S B
  | split {A} {p q r : Path V} : USubsystem S A → r ∈ A →
      p.target = q.source → q.join p = r → 1 < p.nodes.length → 1 < q.nodes.length →
      USubsystem S (insert p (insert q (A \ {r,r.reverse})))
  | delete {A} (v : V) : USubsystem S A →
      USubsystem S {q | ∃ p ∈ A, Path.omitNode v p = q.nodes}

variable [Fintype V]

theorem u_inherit {A B : Set (Path V)} (h : SetStrong (saturate A))
    (hb : USubsystem A B) : SetStrong (saturate B) := by
  induction hb with
  | refl => exact h
  | choose _ hs ih =>
    obtain ⟨E,w,hw⟩ := ih
    refine ⟨E,w,fun p hp => hw _ ?_⟩
    rcases hp with hp|hp
    · exact hs hp
    exact (saturate_reverse _ _).mp (hs hp)
  | @split A p q r _ hr he hj _ _ ih =>
    obtain ⟨E,w,hw⟩ := ih
    have aux (x : Path V) (hx : x ∈ insert p (insert q (A \ {r,r.reverse}))) :
        ∃ y ∈ A, x.nodes <:+: y.nodes := by
      rcases hx with hx|hx|hx
      · change x = p at hx
        subst x
        exact ⟨r,hr,[],q.nodes.tail,by simp [← hj,Path.join_nodes p q he]⟩
      · change x = q at hx
        subst x
        exact ⟨r,hr,p.nodes.dropLast,[],by simp [← hj,Path.join_suffix]⟩
      exact ⟨x,hx.1,List.infix_refl _⟩
    refine ⟨E,w,fun x hx => ?_⟩
    rcases hx with hx|hx
    · obtain ⟨y,hy,hxy⟩ := aux _ hx
      exact (hw y (.inl hy)).segment hxy
    obtain ⟨y,hy,l,r,hl⟩ := aux _ hx
    refine (hw y.reverse ((saturate_reverse _ _).mpr (.inl hy))).segment ⟨r.reverse,l.reverse,?_⟩
    simp [← hl,List.append_assoc]
  | delete v _ ih =>
    obtain ⟨E,w,hw⟩ := ih
    refine ⟨Path.contract E w v,Path.toll E w v,?_⟩
    rintro q (⟨p,hp,he⟩|⟨p,hp,he⟩)
    · exact Path.Optimal.delete p (hw p (.inl hp)) q he
    refine Path.Optimal.delete p.reverse (hw _ ((saturate_reverse _ _).mpr (.inl hp))) q ?_
    simpa [Path.omitNode] using congrArg List.reverse he

def Unordered (x y : U × U) := x = y ∨ x = y.swap

structure UPairing (P Q : I → Path U) where
  ends : ∀ i, Unordered ((P i).source,(P i).target) ((Q i).source,(Q i).target)
  matchSide : Side P ≃ Side Q
  same : ∀ s, Unordered (label P s) (label Q (matchSide s))

namespace UPairing
variable {P Q : I → Path U}

theorem sym {x y : U × U} (h : Unordered x y) : Unordered y x := by
  rcases h with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

def swap (b : UPairing P Q) : UPairing Q P where
  ends i := sym (b.ends i)
  matchSide := b.matchSide.symm
  same s := by simpa using sym (b.same (b.matchSide.symm s))

omit [Fintype V] in
theorem transfer (b : UPairing P Q) (f : U → V) {E : Set (Arc V)}
    (he : ∀ e, e ∈ E → revArc e ∈ E)
    (hw : ∀ i, ((P i).relabel f).Walk E) (i : I) : ((Q i).relabel f).Walk E := by
  rw [Path.walk_sides]
  intro x hx
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hx
  change Path.Allows E (Prod.map f f (label Q ⟨i,k⟩))
  let s := b.swap.matchSide ⟨i,k⟩
  have h : Path.Allows E (Prod.map f f (label P s)) :=
    (Path.walk_sides E f _).mp (hw _) _ (List.get_mem _ _)
  rcases b.swap.same ⟨i,k⟩ with e|e <;> rw [e]
  · exact h
  obtain ⟨h,h'⟩ := h
  exact ⟨Ne.symm h,he _ h'⟩

variable [Fintype I]

theorem cost_eq (b : UPairing P Q) (f : U → V) {w : Vector V} (hw : rev w = w) :
    ∑ i, ((P i).relabel f).cost w = ∑ i, ((Q i).relabel f).cost w := by
  let g := fun x : U × U => edge (f x.1) (f x.2) ⬝ᵥ w
  have eq (s : Side P) : g (label P s) = g (label Q (b.matchSide s)) := by
    rcases b.same s with e|e <;> rw [e]
    unfold g
    rw [← hw,← rev_dot,rev_edge,hw]
    rfl
  have e := Fintype.sum_equiv b.matchSide (fun s => g (label P s))
    (fun s => g (label Q s)) eq
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at e
  simp only [Path.cost_sides]
  exact e

theorem coincide (b : UPairing P Q) (f : U → V)
    (h : UndirectedStrong (fun i => (P i).relabel f)) :
    saturate (imagePaths P f) = saturate (imagePaths Q f) := by
  obtain ⟨E,w,he,hw,hp⟩ := h
  let L i := (P i).relabel f
  let R i := (Q i).relabel f
  have strict (i : I) : R i = L i ∨ R i = (L i).reverse ∨ (L i).cost w < (R i).cost w := by
    by_cases h1 : R i = L i
    · exact .inl h1
    by_cases h2 : R i = (L i).reverse
    · exact .inr (.inl h2)
    right; right
    have ht : (R i).Walk E := b.transfer f he (fun j => (hp j).1) i
    rcases b.ends i with e|e
    · obtain ⟨es,et⟩ := Prod.mk.inj e
      exact (hp i).2 _ ht (by simp [R,es]) (by simp [R,et]) h1
    obtain ⟨es,et⟩ := Prod.mk.inj e
    have hh : (L i).Optimal E w := hp i
    have hl := (hh.reverse he hw).2 _ ht (by simp [L,R,et]) (by simp [L,R,es]) h2
    simpa only [Path.cost_flow,Path.flow_reverse,rev_dot,hw] using hl
  have le (i : I) (_ : i ∈ univ) : (L i).cost w ≤ (R i).cost w := by
    rcases strict i with e|e|hlt
    · rw [e]
    · rw [e,Path.cost_flow,Path.cost_flow,Path.flow_reverse,rev_dot,hw]
    exact hlt.le
  have eq := (sum_eq_sum_iff_of_le le).mp (b.cost_eq f hw)
  have same (i : I) : R i = L i ∨ R i = (L i).reverse :=
    (or_assoc.mpr (strict i)).resolve_right (not_lt.mpr (eq i (mem_univ _)).ge)
  have subset (A B : I → Path V) (hh : ∀ i, A i = B i ∨ A i = (B i).reverse) :
      saturate (Set.range A) ⊆ saturate (Set.range B) := by
    have key (i : I) : A i ∈ saturate (Set.range B) := by
      rcases hh i with e|e <;> rw [e]
      · exact .inl ⟨i,rfl⟩
      exact (saturate_reverse _ _).mpr (.inl ⟨i,rfl⟩)
    rintro x (⟨i,rfl⟩|⟨i,hx⟩)
    · exact key i
    exact (saturate_reverse _ _).mp (hx ▸ key i)
  refine Set.Subset.antisymm (subset L R ?_) (subset R L same)
  intro i
  rcases same i with e|e
  · exact .inl e.symm
  exact .inr (by rw [e,Path.reverse_reverse])

end UPairing
end UniqueShortestPaths
