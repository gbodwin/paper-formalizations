import ShortcutComm

/-!
Independent statement checks for arXiv:2611.08978v1.
This file is kept outside the proof source tree. The tests use the
public results as terms against separately expanded statements.
All common outputs, private answer functions and bit charges are explicit.
-/
namespace PaperComparison
open ShortcutComm Classical
noncomputable section

abbrev G (n : ℕ) := Fin n → Fin n → Prop
abbrev E (n : ℕ) := Finset (Fin n × Fin n)

def permitted {n : ℕ} (g h : G n) (d : ℕ) :=
  (∀ u v, h u v → ∃ k : ℕ, Walk g u v k) ∧
  (∀ u v, (∃ k : ℕ, Walk g u v k) → ∃ k ≤ d, Walk (fun a b => g a b ∨ h a b) u v k)

def arcs {n : ℕ} (s : E n) : G n := fun u v => (u,v) ∈ s

theorem definition_one {n : ℕ} (g h : G n) (d : ℕ) :
    permitted g h d ↔ Valid g h d := Iff.rfl

/-- Page 3. Single public sample space. Every pair of inputs, every draw,
then the separate per-input count of bad draws. -/
theorem theorem_three (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n d : ℕ, 1 ≤ d → d^3 ≤ n →
      ∃ (S : Type) (s : Finset S), s.Nonempty ∧
      ∃ q : S → Protocol (G n) (G n) (E n), ∀ A B,
        (∀ i ∈ s, (∀ u v, (u,v) ∈ (q i).out A B →
            u ≠ v ∧ ∃ k, Walk (fun x y => A x y ∨ B x y) u v k) ∧
          ((q i).out A B).card * d^3 ≤ C * (Nat.clog 2 (n+1) + 1)^2 * n^2 ∧
          (q i).cost A B * d^2 ≤ C * (Nat.clog 2 (n+1) + 1)^2 * n^2) ∧
        n^t * (s.filter fun i =>
            ¬permitted (fun x y => A x y ∨ B x y) (arcs ((q i).out A B)) d).card ≤
          1 * s.card :=
  upper_shared t

abbrev Private (n : ℕ) := Protocol (G n) (G n) ((G n → G n) × (G n → G n))

/-- Use an abstract event so its classical indicator does not depend on a
choice of a decision procedure for a particular conjunction. -/
def indicator (event : Prop) : ℝ := if event then 1 else 0

def solves {n : ℕ} {S : Type} [Fintype S] (μ : Law S) (p : S → Private n) (d : ℕ)
    (ρ : ℝ) (P : G n → Prop) :=
  ∀ A B : G n, P (fun x y => A x y ∨ B x y) →
    1 - ρ ≤ ∑ i : S, μ.weight i * indicator (((p i).out A B).1 A = ((p i).out A B).2 B ∧
        permitted (fun x y => A x y ∨ B x y) (((p i).out A B).1 A) d)

theorem success_test {n : ℕ} {S : Type} [Fintype S] (μ : Law S) (p : S → Private n)
    (d : ℕ) (ρ : ℝ) (P : G n → Prop) : solves μ p d ρ P ↔ Solves μ p d ρ P :=
  Iff.rfl

def acyclic {n : ℕ} (g : G n) := ∀ ⦃u v⦄, g u v → ¬∃ k : ℕ, Walk g v u k

def required (c : ℕ) (ρ : ℝ) (P : (n : ℕ) → G n → Prop) :=
  ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ δ * n →
    ∀ {S : Type} [Fintype S] (μ : Law S) (p : S → Private n) (q : ℕ),
      solves μ p d ρ (P n) →
      (∀ i A B, P n (fun x y => A x y ∨ B x y) → (p i).cost A B ≤ q) →
      b * ((n:ℝ) ^ (2 * (c:ℝ) / (c+1)) / (d:ℝ)^(c-1)) ≤ q

theorem theorem_four (c : ℕ) (hc : 1 ≤ c) {ρ : ℝ} (h : 0 ≤ ρ) (h' : ρ < 1/2) :
    required c ρ (fun _ _ => True) :=
  lower c hc h h'

theorem theorem_twenty_five (c : ℕ) (hc : 1 ≤ c) {ρ : ℝ} (h : 0 ≤ ρ) (h' : ρ < 1/2) :
    required c ρ (fun _ => acyclic) :=
  lower_dag c hc h h'

/-- Appendix A uses sum (length - 1) even though the implementation
indexes the protocol by the distinct edges. Check the equality here. -/
theorem coordinates {n : ℕ} {Q : Paths.Family (Fin n)} (h : Paths.System Q) :
    (Paths.edges Q).card = ∑ p ∈ Q, (p.length - 1) := by
  have hdis : (Q : Set (List (Fin n))).PairwiseDisjoint Initial.links :=
    fun _ hp _ hq hn => h.disjoint hp hq hn
  rw [Paths.edges, Finset.card_biUnion hdis]
  exact Finset.sum_congr rfl (fun p hp => Paths.links_count (h.simple p hp))

/-- Page 11, Claim 18. With no marks, ask for exactly k vertices
and a simple path. The implementation can recover a prefix of length k. -/
theorem claim_eighteen {n D k : ℕ} (A B : G n) (x : Fin n) (l : Fin n → ℕ)
    (hfixed : Labels.Fixed (A ⊔ B) ∅ D l) (hdag : DAG (A ⊔ B))
    (hk : 1 ≤ k) (hD : k ≤ D) :
    k ≤ l x ↔ ∃ xs, Labels.Route (A ⊔ B) x xs ∧ (x :: xs).Nodup ∧ (x :: xs).length = k := by
  constructor
  · intro h
    obtain ⟨route,len,_⟩ := Capped.take_spec (x := x) hfixed (k-1) (by omega)
    exact ⟨_,route,route.simple hdag,by rw [List.length_cons,len]; omega⟩
  · rintro ⟨xs,route,_,len⟩
    exact (Capped.count_iff hfixed hdag x hD).mpr ⟨xs,route,len.ge⟩

/-- The advertised numerical constant is sufficient for each branch
of the construction, including the endpoint d = 100. -/
theorem explicit_bound (n d t : ℕ) (hd : 1 ≤ d) (hn : d ^ 3 ≤ n) :
    ∃ (Y Ω : Type) (p : Public (G n) (G n) Y Ω (E n)),
      Upper.Guarantee n d t (1000000 * (t+5)^2) p := by
  by_cases hu : d < 100
  · exact ⟨_,_,_,Upper.small_spec hd hu t⟩
  · exact ⟨_,_,_,Upper.large_spec (by omega) hn t⟩

/-- Definition 5. Bob's leaf function may consult his own vector.
The per-input test must recognize all and only disjoint pairs. -/
theorem definition_five {I S : Type} [Fintype I] [Fintype S]
    (μ : Law S) (p : S → Protocol (I → Bool) (I → Bool) ((I → Bool) → Bool))
    {ρ : ℝ} {q : ℕ} (h : 0 ≤ ρ) (hr : ρ < 1/2)
    (hs : ∀ x y : I → Bool, 1 - ρ ≤ ∑ s : S, μ.weight s * indicator
      (((p s).out x y) y = true ↔ ∀ i, x i = false ∨ y i = false))
    (hc : ∀ s x y, (p s).cost x y ≤ q) :
    ((1-2*ρ)^2 / 256) * (Fintype.card I : ℝ) ≤ q :=
  disjLower (μ := μ) (p := p) h hr hs hc

/-- An arbitrary tape type need not be finite. Its joint success
profile has a probability distribution before the inputs are chosen. -/
theorem arbitrary_tapes (c : ℕ) (hc : 1 ≤ c) {ρ : ℝ} (h : 0 ≤ ρ) (h' : ρ < 1/2) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ δ * n →
      ∀ {Ω : Type} (p : Ω → Private n) (μ : Law (PublicTapes.Profile p d))
        (q : ℕ) (P : G n → Prop), (∀ g, acyclic g → P g) →
        (∀ A B : G n, P (fun u v => A u v ∨ B u v) →
          1 - ρ ≤ ∑ i, μ.weight i * indicator (i.val A B)) →
        (∀ (ω : Ω) (A B : G n), P (fun u v => A u v ∨ B u v) → (p ω).cost A B ≤ q) →
        b * ((n:ℝ) ^ (2 * (c:ℝ) / (c+1)) / (d:ℝ)^(c-1)) ≤ q :=
  lower_tapes c hc h h'

#print axioms explicit_bound
#print axioms definition_five
#print axioms arbitrary_tapes
#print axioms claim_eighteen
#print axioms theorem_three
#print axioms theorem_four
#print axioms theorem_twenty_five
#print axioms coordinates
#check ShortcutComm.lower_tapes
#check ShortcutComm.pathInput
#check ShortcutComm.disjLower
#check ShortcutComm.Queries.all_queries

end
end PaperComparison

namespace PaperComparison
open ShortcutComm Classical
noncomputable section

/-- §2.1.1. Before sampling, all maps are fixed. On each input,
the good draw works for all H, even ones chosen after seeing the draw. -/
theorem overview_transfer {n D : ℕ} (A B : G n) (hd : 1 ≤ D) (hn : D ≤ n) (t : ℕ) :
    let s := Overview.draw n D t
    n^t * (s.filter (fun R => ¬ ∀ H d,
      permitted ((Overview.forest R).out A B) H d →
        permitted (fun x y => A x y ∨ B x y) H (max D d))).card ≤ 1 * s.card := by
  have hh := Overview.transfer A B hd hn t
  unfold Chance.Bound at hh
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) hh
  intro R hR
  obtain ⟨hr,hbad⟩ := Finset.mem_filter.mp hR
  apply Chance.mem_bad.mpr
  refine ⟨hr,?_⟩
  intro h
  apply hbad
  intro H d hv
  exact h.2 H d hv

theorem simple_cost (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n D : ℕ, 1 ≤ D → D^3 ≤ n →
      ∃ f : G n → E n, (Overview.draw n D t).Nonempty ∧ ∀ A B : G n,
        (∀ R ∈ Overview.draw n D t, let q := (Overview.forest R).map f
          (q.out A B).card * D^3 ≤ C * (Nat.clog 2 (n+1) + 1)^2 * n^2 ∧
          q.cost A B * D ≤
            (32 * ((t+4) * Nat.clog 2 (n+1)) + 1) * 16 * Nat.clog 2 (n+1) * n^2) ∧
        n^t * ((Overview.draw n D t).filter (fun R =>
          ¬ permitted (fun x y => A x y ∨ B x y)
            (arcs (((Overview.forest R).map f).out A B)) D)).card ≤
            1 * (Overview.draw n D t).card := Overview.simple t

/-- No size or disjointness assumption on the parties' answers or inputs. -/
def numeric (r : ℕ) (a ρ : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ D : ℕ, 1 ≤ D → D^r ≤ n →
    ∀ {S : Type} [Fintype S] (μ : Law S) (p : S → Private n) (q : ℕ),
      solves μ p D ρ acyclic →
      (∀ i A B, acyclic (fun x y => A x y ∨ B x y) → (p i).cost A B ≤ q) →
      b * (n:ℝ)^a ≤ q

theorem illustrations {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1/2) :
    numeric 3 1 ρ ∧ numeric 4 (13/12) ρ := by
  obtain ⟨b,hb,N,h⟩ := Examples.powers 2 (by decide) h0 h1
  constructor
  · refine ⟨b,hb,N,?_⟩
    intro n hn d hd hs S _ μ p q hsol hq
    have he : Examples.exponent 2 (1 / (↑(3:ℕ):ℝ)) = 1 := by norm_num [Examples.exponent]
    rw [← he]
    exact h n hn d 3 hd (by decide) hs μ p q hsol hq
  · refine ⟨b,hb,N,?_⟩
    intro n hn d hd hs S _ μ p q hsol hq
    have he : Examples.exponent 2 (1 / (↑(4:ℕ):ℝ)) = 13/12 := by norm_num [Examples.exponent]
    rw [← he]
    exact h n hn d 4 hd (by decide) hs μ p q hsol hq

#print axioms overview_transfer
#print axioms simple_cost
#print axioms illustrations

end
end PaperComparison

namespace PaperComparison
open ShortcutComm Classical
noncomputable section

/-- The sum over a uniform k-subset is exactly proportional to k. -/
theorem sampled_vertices {n : ℕ} (Q : Finset (List (Fin n)))
    (h : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint p.toFinset q.toFinset) (k : ℕ) :
    Q.card * (∑ S ∈ Q.powersetCard k, (S.biUnion List.toFinset).card) =
      (Q.powersetCard k).card * k * (Q.biUnion List.toFinset).card :=
  SampleCost.mean Q (fun p hp q hq hn => h p hp q hq hn) k

/-- An exact reverse table includes every source, even if it is
outside the independent vertex sample. -/
theorem reverse_queries {n : ℕ} (A B : G n) (S : Finset (List (Fin n))) (x y : Fin n) :
    (SampleCost.reverseBFS S).out A B x y ↔
      (∃ p ∈ S, y ∈ p) ∧ ∃ k, Walk (fun a b => A a b ∨ B a b) x y k := by
  rw [(SampleCost.reverse_spec A B S).1]
  simp only [SampleCost.table,SampleCost.roots,Finset.mem_biUnion,List.mem_toFinset,Reach]
  rfl

/-- Exact uniform ceiling, bit cost and public abort on the chosen
cover of the reduced DAG. No assumption bounds the sampled volume. -/
theorem comparison_five {D : ℕ} {A B : G (D^3)}
    (hg : acyclic (fun x y => A x y ∨ B x y)) (hd : 1 ≤ D) (h : ℕ) :
    let V := Fin (D^3)
    let s := ((Dags.prepare V D).out A B).1
    let a := Bypass.residual s A
    let b := Bypass.residual s B
    let P := (Cover.pathCover V D).out a b
    let Q := P.toFinset
    let U := Q.powersetCard (min Q.card ((32*h*Q.card + D - 1) / D))
    let M := (32*h+2) * D^2
    let C := 8 * (32*h+2) * Nat.clog 2 (D^3 + 1) * D^5
    U.Nonempty ∧
    (∑ S ∈ U, (S.biUnion List.toFinset).card) ≤ U.card * M ∧
    (∑ S ∈ U, (SampleCost.reverseBFS S).cost a b) ≤ U.card * C ∧
    (∀ S, (SampleCost.capped (4*M) S).cost a b ≤ 4*C) ∧
    4 * (U.filter (fun S => ¬ (SampleCost.capped (4*M) S).out a b =
      some (SampleCost.table (a ⊔ b) S))).card ≤ 1 * U.card :=
  by
    have proof := SampleCost.chosen (D := D) (A := A) (B := B) hg hd h
    simp only [Sampling.samples, Sampling.size, Sampling.ceilDiv, Upper.width,
      SampleCost.roots, Chance.Bound, Chance.bad] at proof
    exact proof

#print axioms sampled_vertices
#print axioms reverse_queries
#print axioms comparison_five

end
end PaperComparison

