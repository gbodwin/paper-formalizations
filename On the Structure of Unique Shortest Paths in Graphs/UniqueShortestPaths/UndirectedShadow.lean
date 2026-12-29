import UniqueShortestPaths.ShadowSurfaces

/-! The undirected implication of the §4.4 shadow test. On a
competing walk the choice of orientation is independent at each step.
An obstruction need not have distinct images under the map. -/
noncomputable section
namespace UniqueShortestPaths
open Set Surface
universe u v w
variable {I : Type u} {V : Type v} {U J : Type*}

def UShadowSafe (P : J → Path U) (S : I → Path V) (f : U → V) :=
  ShadowSafe (saturate (range P)) (both S) f

theorem undirected_4_5 [Fintype U] [Fintype V] {P : J → Path U} {S : I → Path V}
    {f : U → V} (hs : UShadowSafe P S f) (hn : ¬ UndirectedStrong P) :
    ¬ UndirectedStrong S := by
  rw [UShadowSafe,saturate_range] at hs
  rw [corollary_1_15] at hn ⊢
  exact lemma_4_5 hs hn

def AvoidsUShadows (S : I → Path V) :=
  ∀ (K W E X : Type w) [TopologicalSpace X] (A B : K → Path W) (d : Decomposition K W E X),
    d.Unoriented A B → saturate (range A) ≠ saturate (range B) → ∀ f : W → V, ¬ UShadowSafe A S f

theorem undirected_4_6_forward [Fintype V] [Fintype I] (S : I → Path V)
    (h : UndirectedStrong S) :
    (∀ i, (S i).Simple) ∧ Consistent (both S) ∧ AvoidsUShadows.{u,v,w} S := by
  obtain ⟨hs,hc,_⟩ := (geometry_1_13 S).mp h
  refine ⟨hs,hc,?_⟩
  intro K W E X _ A B d ho hd f hsafe
  let _ := d.hausdorff
  let _ := d.finite.2.1
  let _ := Fintype.ofFinite W
  refine undirected_4_5 hsafe (fun hA => ?_) h
  have hi (P : K → Path W) : imagePaths P id = range P := by
    simp only [imagePaths,Path.relabel_id]
  have he : saturate (imagePaths A id) ≠ saturate (imagePaths B id) := by
    rwa [hi,hi]
  apply (d.undirected ho id ((u_range A).mpr hA) he).1
  rw [hi]
  exact .refl

open scoped Classical

/-- Doubling an undirected subsystem can be realized by ordinary
subsystem operations when the source has a shadow-safe map to a simple,
consistent target. The two splits remove both directions of the old path. -/
theorem doubled_subsystem {T A : Set (Path U)} {S : I → Path V} {f : U → V}
    (hs : ∀ i, (S i).Simple) (hc : Consistent S) (h : ShadowSafe (saturate T) S f)
    (ha : USubsystem T A) : Subsystem (saturate T) (saturate A) := by
  induction ha with
  | refl => exact .refl
  | choose _ hsub ih =>
    apply ih.subset
    rintro p (hp|hp)
    · exact hsub hp
    exact (saturate_reverse _ _).mp (hsub hp)
  | @split B p q r _ hr he hj hl hk ih =>
    have safe := lemma_4_4 hs hc h ih
    obtain ⟨i,hi⟩ := Shadow.mapped safe (show r ∈ saturate B from .inl hr)
    have simple : r.Simple := (hi.nodup (hs i)).of_map _
    have len : r.nodes.length + 1 = p.nodes.length + q.nodes.length := by
      rw [← hj,Path.join_nodes p q he,List.length_append,List.length_tail]
      omega
    have hne : r.reverse ≠ r := by
      intro eq
      have hone := Shadow.one simple (by simpa using congrArg Path.target eq)
      rw [hone,List.length_singleton] at len
      omega
    have hn (u : Path U) (hu : u.nodes.length < r.nodes.length) : u ≠ r.reverse := by
      rintro rfl
      simp at hu
    have h₁ := ih.split (.inl hr) he hj hl hk
    have hr' : r.reverse ∈ insert p (insert q (saturate B \ {r})) :=
      .inr (.inr ⟨(saturate_reverse _ _).mpr (.inl hr),hne⟩)
    have he' : q.reverse.target = p.reverse.source := by simpa using he.symm
    have hj' : p.reverse.join q.reverse = r.reverse := by
      apply Path.nodes_inj
      rw [Path.join_nodes _ _ he',← hj,Path.nodes_reverse (q.join p),Path.join_suffix]
      simp
    have h₂ := h₁.split hr' he' hj' (by simpa using hk) (by simpa using hl)
    apply h₂.subset
    rintro x (hx|hx)
    · rcases hx with hx|hx|hx
      · change x = p at hx
        subst x
        exact .inr (.inr ⟨.inl rfl,hn p (by omega)⟩)
      · change x = q at hx
        subst x
        exact .inr (.inr ⟨.inr (.inl rfl),hn q (by omega)⟩)
      exact .inr (.inr ⟨.inr (.inr ⟨.inl hx.1,fun eq => hx.2 (.inl eq)⟩),
        fun eq => hx.2 (.inr eq)⟩)
    rcases hx with hx|hx|hx
    · exact .inr (.inl (by simpa using congrArg Path.reverse (show x.reverse = p from hx)))
    · exact .inl (by simpa using congrArg Path.reverse (show x.reverse = q from hx))
    refine .inr (.inr ⟨.inr (.inr ⟨.inr hx.1,?_⟩),?_⟩)
    · rintro (rfl : x = r)
      exact hx.2 (.inr rfl)
    rintro (rfl : x = r.reverse)
    exact hx.2 (.inl (Path.reverse_reverse _))
  | delete v _ ih =>
    apply (ih.delete v).subset
    rintro q (⟨p,hp,he⟩|⟨p,hp,he⟩)
    · exact ⟨p,.inl hp,he⟩
    exact ⟨p.reverse,(saturate_reverse _ _).mpr (.inl hp),
      by simpa [Path.omitNode] using congrArg List.reverse he⟩

open UniqueShortestPaths.Minimal
variable {W : Type v} {S : I → Path W}

def USmaller (T : Set (Path W)) :=
  ∃ (J U E X : Type w) (_ : TopologicalSpace X) (A B : J → Path U)
    (d : Decomposition J U E X) (k : U ↪ W),
    d.Unoriented A B ∧ saturate (range A) ≠ saturate (range B) ∧
    USubsystem T (imagePaths A k) ∧ (saturate (imagePaths A k) ≠ saturate T ∨ ¬ Function.Surjective k)

def uObstructionSize (S : I → Path W) (n : ℕ) :=
  ∃ (J U E X : Type w) (_ : TopologicalSpace X) (A B : J → Path U)
    (d : Decomposition J U E X) (f : U → W),
    d.Unoriented A B ∧ saturate (range A) ≠ saturate (range B) ∧
    UShadowSafe A S f ∧ size (range (both A)) + Nat.card U = n

theorem minimal_u_shadow (hs : ∀ i, (S i).Simple) (hc : Consistent (both S))
    (h : ¬ AvoidsUShadows.{u,v,w} S) :
    ∃ (J U E X : Type w) (_ : TopologicalSpace X) (A B : J → Path U)
    (d : Decomposition J U E X) (f : U → W),
    d.Unoriented A B ∧ saturate (range A) ≠ saturate (range B) ∧
    UShadowSafe A S f ∧ ¬ USmaller.{w,w} (range A) := by
  have hx : ∃ n, uObstructionSize.{u,v,w} S n := by
    by_contra hn
    exact h fun J U E X inst A B d ho hd f ha =>
      hn ⟨_,J,U,E,X,inst,A,B,d,f,ho,hd,ha,rfl⟩
  obtain ⟨J,U,E,X,inst,A,B,d,f,ho,hd,ha,he⟩ := Nat.find_spec hx
  refine ⟨J,U,E,X,inst,A,B,d,f,ho,hd,ha,?_⟩
  rintro ⟨K,Z,D,Y,top,P,Q,c,k,hp,hq,ht,hn⟩
  have hs' : ∀ i, (both S i).Simple := by
    rintro ⟨_|_,i⟩
    · exact hs i
    exact (Path.simple_reverse _).mpr (hs i)
  have hdbl := doubled_subsystem hs' hc ha ht
  have hr := lemma_4_4 hs' hc ha hdbl
  have eq : saturate (imagePaths P k) = imagePaths (both P) k := by
    unfold imagePaths
    rw [saturate_range]
    apply congrArg Set.range
    funext i
    rcases i with ⟨_|_,i⟩
    · rfl
    exact Path.nodes_inj (by simp [both])
  rw [eq] at hr
  have safe : UShadowSafe P S (f ∘ k) := by
    rw [UShadowSafe,saturate_range]
    exact Shadow.through hr (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
      (fun _ _ _ _ _ eq => k.injective eq)
  have hmin : Nat.find hx ≤ size (range (both P)) + Nat.card Z :=
    Nat.find_min' hx ⟨K,Z,D,Y,top,P,Q,c,f ∘ k,hp,hq,safe,rfl⟩
  let _ := d.hausdorff
  let _ := c.hausdorff
  let _ := d.finite.1
  let _ := c.finite.1
  let _ := d.finite.2.1
  let _ := c.finite.2.1
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite Z
  rw [eq,saturate_range A] at hdbl
  rw [eq,saturate_range A] at hn
  have hlt := (Minimal.descend (finite_range (both A)) hdbl).2
  have im : imagePaths (both P) k = (fun p : Path Z => p.relabel k) '' range (both P) :=
    Set.range_comp (fun p : Path Z => p.relabel k) (both P)
  have hm : size (imagePaths (both P) k) = size (range (both P)) := by
    rw [im,Minimal.embedding (finite_range (both P)) k]
  have hcard : Nat.card Z ≤ Nat.card U := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective k k.injective
  rcases hlt with heq|hlt
  · have hn' := hn.resolve_left (not_not.mpr heq)
    have hsmall : Nat.card Z < Nat.card U := by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_not_surjective k k.injective hn'
    rw [heq] at hm
    omega
  omega

end UniqueShortestPaths
end
