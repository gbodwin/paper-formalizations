import FixedStretch
open SimpleGraph VFTSpanners FixedStretch
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/- Consumer contracts. Expose bounds and fault quantifiers outside the
implementation wrappers. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k f : ℕ) (hk : 0 < k) (hf : 0 < f)
    (hw : ∀ a (p : G.Walk a a), 0 ≤ walkWeight w p) :
    ∃ A B : SimpleGraph V, A ≤ G ∧ B ≤ G ∧
      (∀ F : Finset V, F.card ≤ f → ∀ x y, faultDistance A w F x y ≤
        ((2*k-1 : ℕ) : ℝ≥0∞) * faultDistance G w F x y) ∧
      (∀ F : Finset (Sym2 V), F.card ≤ f → ∀ x y,
        faultDistance (B.deleteEdges F) w ∅ x y ≤
        ((2*k-1 : ℕ) : ℝ≥0∞) * faultDistance (G.deleteEdges F) w ∅ x y) ∧
      A.edgeFinset.card^k ≤ 72^k*(Fintype.card V)^(k+1)*f^(k-1) ∧
      B.edgeFinset.card^k ≤ 72^k*(Fintype.card V)^(k+1)*f^(k-1) := by
  obtain ⟨⟨a,b⟩,c,⟨d,e⟩,g⟩ := theorem1_closed G w k f hk hf hw
  exact ⟨_,_,a,d,b,e,c,g⟩

example (k : ℕ) (hk : 1 ≤ k) (h : GirthFamily k) :
    ∃ C : ℕ, 0 < C ∧ ∀ f : ℕ, 1 ≤ f → ∀ N : ℕ, ∃ n : ℕ,
      let W := Fin n × Fin ((f+1)/2)
      N ≤ Fintype.card W ∧ ∃ H : SimpleGraph W,
        f^(k-1)*(Fintype.card W)^(k+1) ≤ C*H.edgeFinset.card^k ∧
        (∀ J : SimpleGraph W, VFT H J unitW (2*k-1) f → J = H) ∧
        InputBound H .vertex (2*k-1) f := by
  obtain ⟨C,hC,a⟩ := theorems2_4 k hk h
  refine ⟨C,hC,?_⟩
  intro f hf N
  obtain ⟨n,hn,G,hg,hj,hs,_⟩ := a f hf N
  refine ⟨n,by simpa [copies] using hn,blow G ((f+1)/2),?_,hj,vertex_input hs⟩
  simp only [Large,scale,mul_one] at hg
  exact hg

example (k : ℕ) (hk : 2 ≤ k) (h : GirthFamily k) :
    ∃ C : ℕ, 0 < C ∧ ∀ f : ℕ, 1 ≤ f → ∀ N : ℕ, ∃ n : ℕ,
      let W := Fin n × Fin (if k = 2 then (f+1)/2 else Nat.sqrt f)
      let d := if k = 2 then 1 else 2
      N ≤ Fintype.card W ∧ ∃ H : SimpleGraph W,
        f^(k-1)*(Fintype.card W)^((k+1)*d) ≤ C*H.edgeFinset.card^(k*d) ∧
        (∀ J : SimpleGraph W, EFT H J unitW (2*k-1) f → J = H) ∧
        SubgraphBound H .edge (2*k-1) f ∧ BinaryBound H .edge (2*k-1) f := by
  obtain ⟨C,hC,a⟩ := theorems3_5 k (by omega) h
  refine ⟨C,hC,?_⟩
  intro f hf N
  obtain ⟨n,hn,G,hg,hj,hs,hb⟩ := a f hf N
  exact ⟨n,by simpa [copies] using hn,blow G (copies .edge k f),hg,hj,hs,hb⟩

example : ∀ n : ℕ, 16 ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ x (p : G.Walk x x), p.IsCycle → 4 < p.length) ∧
    n^3 ≤ 4096 * G.edgeFinset.card^2 := lemma4

example : FamilyConclusion .vertex 3 ∧ FamilyConclusion .edge 3 :=
  ⟨theorems2_4 3 (by decide) girth_three,theorems3_5 3 (by decide) girth_three⟩

example : ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    (∀ x (q : G.Walk x x), q.IsCycle → 10 < q.length) ∧
    n^6 ≤ c * G.edgeFinset.card^5 := Hex.girth_five

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (hk : 1 ≤ k) (hn : 0 < Fintype.card V)
    (hm : 4^k*(Fintype.card V)^(k+1) ≤ G.edgeFinset.card^k) :
    ∃ S : Finset V, S.Nonempty ∧
      (∃ D : ℕ, ∀ x : S, D ≤ (G.induce (↑S : Set V)).degree x ∧
        (G.induce (↑S : Set V)).degree x ≤ 16*8^(2*k)*D) ∧
      Fintype.card V ≤ S.card^(2*k) ∧ G.edgeFinset.card^k*S.card^(k+1) ≤
        (4*(G.induce (↑S : Set V)).edgeFinset.card)^k*(Fintype.card V)^(k+1) := by
  simpa only [Reg.Regular,Reg.ratio,Reg.edges,← mul_assoc,show (4:ℕ)*4 = 16 from rfl] using
    Reg.lemma5 G k hk hn hm

example (f : ℕ) (hf : 1 ≤ f) :
    ¬ ∃ bits, Fits .edge 3 f bits ∧
      (∀ C : ℕ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C*bits n^2 < f*n^3) := by
  simpa only [scale,ite_true,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,mul_one,
    pow_one,PowerLittleO] using theorem5 2 f (by decide) hf girth_two

open Filter Asymptotics
example (f : ℕ) (hf : 1 ≤ f) :
    ¬ ∃ bits, Fits .edge 3 f bits ∧
      (fun n => (bits n : ℝ)) =o[atTop] fun n : ℕ => (f : ℝ)^(1/2:ℝ)*(n : ℝ)^(3/2:ℝ) := by
  have h := theorem5_real 2 f (by decide) hf girth_two
  unfold growth at h
  norm_num [scale] at h ⊢
  exact h

example (k f : ℕ) (hk : 3 ≤ k) (hf : 1 ≤ f) (hg : GirthFamily k) :
    ¬ ∃ bits, Fits .edge (2*k-1) f bits ∧
      (fun n => (bits n : ℝ)) =o[atTop] fun n : ℕ =>
        (f : ℝ)^(1/2-1/(2*(k:ℝ)))*(n : ℝ)^(1+1/(k:ℝ)) := by
  have h : growth (scale .edge k) k f = fun n : ℕ =>
      (f : ℝ)^(1/2-1/(2*(k:ℝ)))*(n : ℝ)^(1+1/(k:ℝ)) := by
    funext n
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp only [growth,scale,ite_eq_right (show k ≠ 2 by omega),Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    congr 2 <;> field_simp
  rw [← h]
  exact theorem5_real k f (by omega) hf hg

example (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (hg : GirthFamily k) :
    ¬ ∃ bits, Fits .vertex (2*k-1) f bits ∧
      (fun n => (bits n : ℝ)) =o[atTop] fun n : ℕ =>
        (f : ℝ)^(1-1/(k:ℝ))*(n : ℝ)^(1+1/(k:ℝ)) := by
  have h : growth 1 k f = fun n : ℕ =>
      (f : ℝ)^(1-1/(k:ℝ))*(n : ℝ)^(1+1/(k:ℝ)) := by
    funext n
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp only [growth, mul_one, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_add,Nat.cast_one]
    congr 2 <;> field_simp
  rw [← h]
  exact theorem4_real k f hk hf hg

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (2*G.edgeFinset.card)^4 ≤
      Fintype.card V ^ 4 * ∑ a, (G.finsetWalkLength 4 a a).card := by
  rw [Consumer.four_count]
  exact lemma3 G

/- Consumer review for the C.3 obstruction. No graph-dependent argument
is passed to the decoder. It receives exactly the text's fault set F,
which must be included in the encoded subgraph H. -/
example (k C : ℕ) (hk : 2 ≤ k) :
    ∃ F₀ : ℕ, ∀ f ≥ F₀, ∃ N : ℕ, ∀ n ≥ N,
      ∀ G : SimpleGraph (Fin n),
        (∀ x (p : G.Walk x x), p.IsCycle → 2*k < p.length) →
        let t := if k = 2 then (f+1)/2 else Nat.sqrt f
        let d := if k = 2 then 1 else 2
        let X := Fin n × Fin t
        ∃ (b : ℕ) (encode : SimpleGraph X → List Bool)
          (read : List Bool → X → X → Finset (Sym2 X) → ℝ≥0∞),
          C*b^(k*d) < f^(k-1)*(n*t)^((k+1)*d) ∧
          (∀ H, (encode H).length = b) ∧
          ∀ H, (∀ ⦃x y⦄, H.Adj x y → G.Adj x.1 y.1) →
          ∀ a b (F : Finset (Sym2 X)), F.card ≤ f → (↑F : Set (Sym2 X)) ⊆ H.edgeSet →
            let δ := faultDistance (H.deleteEdges F) (fun _ => 1) ∅ a b
            δ ≤ read (encode H) a b F ∧ read (encode H) a b F ≤
              ((2*k-1 : ℕ) : ℝ≥0∞) * δ := by
  obtain ⟨F₀,hF⟩ := Grouping.host_uniform_fails k C hk
  refine ⟨F₀,?_⟩
  intro f hf
  obtain ⟨N,hN⟩ := hF f hf
  refine ⟨N,?_⟩
  intro n hn G hg
  obtain ⟨b,⟨enc,read,hlen,hread⟩,hb⟩ := hN n hn G hg
  refine ⟨b,enc,fun bits a z F => read bits a z ⟨∅,F⟩,hb,hlen,?_⟩
  intro H hH a z F hf' he
  exact hread H hH a z ⟨∅,F⟩ ⟨rfl,hf',fun _ h => he h⟩

example (R : ℕ) (hR : 0 < R) :
    ∃ F : ℕ, ∀ f ≥ F, ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      let J := blow G ((f+1)/2)
      n^3 ≤ 4096 * G.edgeFinset.card^2 ∧
      ¬ InputBound J .edge 3 f ∧
      ∃ b, Grouping.Compress J 3 f b ∧ R*b < G.edgeFinset.card*((f+1)/2)^2 := by
  obtain ⟨F,hF⟩ := Grouping.stretch_three R hR
  refine ⟨F,?_⟩
  intro f hf
  obtain ⟨N,hN⟩ := hF f hf
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨G,_,hm,_,_,_,hbad,b,hb,hs⟩ := hN n hn
  rw [edge_count] at hs
  exact ⟨G,hm,hbad,b,hb,hs⟩

/- A single space function on both parameters. Every graph is covered.
The query must name actual input edges. -/
example : ∃ B : ℕ → ℕ → ℕ,
    (∀ (f : ℕ) (X : Type) [Fintype X] [DecidableEq X],
      ∃ (enc : SimpleGraph X → List Bool)
        (read : List Bool → X → X → Finset (Sym2 X) → ℝ≥0∞),
      (∀ H, (enc H).length ≤ B f (Fintype.card X)) ∧
      ∀ H a b (F : Finset (Sym2 X)), F.card ≤ f → (↑F : Set (Sym2 X)) ⊆ H.edgeSet →
        let δ := faultDistance (H.deleteEdges F) (fun _ => 1) ∅ a b
        δ ≤ read (enc H) a b F ∧ read (enc H) a b F ≤ 3 * δ) ∧
    (∀ P C : ℕ, 0 < P → ∃ N : ℕ, ∀ n ≥ N, ∀ f ≤ P*n, n ≤ P*f → C*(B f n)^2 < f*n^3) ∧
    (∀ i : ℕ, ∃ f ≥ i, 0 < f ∧ (i+1)*(B f ((i+1)*f))^2 < f*((i+1)*f)^3) := by
  refine ⟨Rectangle.bits,?_,Rectangle.diagonal,fun i =>
    Rectangle.separated (i+1) (i+1) i (Nat.succ_pos _)⟩
  intro f X _ _
  obtain ⟨enc,read,hlen,hread⟩ := Rectangle.fits f X
  refine ⟨enc,fun w a b F => read w a b ⟨∅,F⟩,hlen,?_⟩
  intro H a b F hf he
  have h := hread H a b ⟨∅,F⟩ ⟨rfl,hf,fun _ h => he h⟩
  rw [Nat.cast_ofNat] at h
  exact h

/- Exact order of quantifiers. The local bound remains an explicit premise.
The budget is fixed before every order in the tail. -/
example (hl : Transfer.LocalBounds) (C : ℕ) (hc : 0 < C) :
    ∃ f : ℕ, 1 ≤ f ∧ ∃ b : ℕ → ℕ, (∃ N : ℕ, ∀ n ≥ N, C*(b n)^2 < f*n^3) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V],
      ∃ (enc : SimpleGraph V → List Bool)
        (read : List Bool → V → V → Finset (Sym2 V) → ℝ≥0∞),
      (∀ H, (enc H).length ≤ b (Fintype.card V)) ∧
      ∀ H a z (F : Finset (Sym2 V)), F.card ≤ f → (↑F : Set (Sym2 V)) ⊆ H.edgeSet →
        let δ := faultDistance (H.deleteEdges F) (fun _ => 1) ∅ a z
        δ ≤ read (enc H) a z F ∧ read (enc H) a z F ≤ 3 * δ := by
  have hn := Transfer.reduction hl
  unfold Transfer.Uniform at hn
  push Not at hn
  obtain ⟨f,hf,b,fit,N,hN⟩ := hn C hc
  refine ⟨f,hf,b,⟨N,hN⟩,?_⟩
  intro V _ _
  obtain ⟨enc,read,hlen,hread⟩ := fit V
  refine ⟨enc,fun w a z F => read w a z ⟨∅,F⟩,hlen,?_⟩
  intro H a z F he hs
  have h := hread H a z ⟨∅,F⟩ ⟨rfl,he,fun _ h => hs h⟩
  rw [Nat.cast_ofNat] at h
  exact h

example {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (P : Finset (X × Y))
    (hp : P ⊆ A ×ˢ B) (g : ℕ)
    (h₁ : 2*A.card*g ≤ P.card) (h₂ : 8*A.card*B.card^2*g ≤ P.card^2)
    (R C : (X × Y) → (X × Y) → Prop)
    (hr : ∀ y ∈ P, (P.filter fun z => z.1 = y.1 ∧ R y z).card ≤ g)
    (hc : ∀ y ∈ P, (P.filter fun z => z.2 = y.2 ∧ C y z).card ≤ g) :
    let W := (P ×ˢ P).filter fun s => s.1.1 = s.2.1 ∧ ¬ R s.1 s.2
    P.card^4 ≤ 8*A.card^2*B.card^2*
      ((W ×ˢ W).filter fun p =>
        (p.1.1.2,p.1.2.2) = (p.2.1.2,p.2.2.2) ∧
          ¬ (C p.1.1 p.2.1 ∨ C p.1.2 p.2.2)).card := by
  simpa only [Transfer.boxes,Transfer.pairs] using Transfer.supersaturation A B P hp R C g hr hc h₁ h₂

/- Independent consumer for the unconditional result. A single absolute
constant, then all large h, then the order threshold and the common code. -/
example : ∃ K H : ℕ, ∀ h ≥ H, ∃ N : ℕ, ∃ bits : ℕ → ℕ,
    (∀ n ≥ N, bits n ^ 2 ≤ K*h^2*n^3) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V],
    ∃ (enc : SimpleGraph V → List Bool)
      (read : List Bool → V → V → Finset (Sym2 V) → ℝ≥0∞),
      (∀ G, (enc G).length ≤ bits (Fintype.card V)) ∧
      ∀ G x y (F : Finset (Sym2 V)), F.card ≤ h^4 →
        (↑F : Set (Sym2 V)) ⊆ G.edgeSet →
        let δ := faultDistance (G.deleteEdges F) (fun _ => 1) ∅ x y
        δ ≤ read (enc G) x y F ∧ read (enc G) x y F ≤ 3 * δ := by
  obtain ⟨K,H,ok⟩ := Transfer.unweighted_oracle
  refine ⟨K,H,?_⟩
  intro h hh
  obtain ⟨N,bits,fit,hle⟩ := ok h hh
  refine ⟨N,bits,hle,?_⟩
  intro V _ _
  obtain ⟨enc,read,hlen,correct⟩ := fit V
  refine ⟨enc,fun w x y F => read w x y ⟨∅,F⟩,hlen,?_⟩
  intro G x y F hF hsub
  have h' := correct G x y ⟨∅,F⟩ ⟨rfl,hF,fun _ he => hsub he⟩
  rw [Nat.cast_ofNat] at h'
  exact h'

example (C : ℕ) (hc : 0 < C) : ∃ f ≥ 1, ∃ bits : ℕ → ℕ, Fits .edge 3 f bits ∧
    ∃ N : ℕ, ∀ n ≥ N, C * (bits n)^2 < f*n^3 := by
  have h := Transfer.not_uniform
  unfold Transfer.Uniform at h
  push Not at h
  exact h C hc
