import PathDiscrepancy.Transfer
import PathDiscrepancy.Place

/-! A finite form of §6. The external layered rows are given on the
integer grid. The proof constructs the shifted straight drawing, suppresses
the extra cut sites and transports a column witness to the retained graph. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
universe v
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {S : Finset Node} {ψ : ℕ → R}
variable {I : Type v} {P : Finset I} {paths : I → List Node}

theorem move_columns {n B : ℕ} {loc : Node → Site C}
    (draw : placed ψ S loc) (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (hard : lowerWitness P S (fun i => (paths i).toFinset) n B) :
    lowerWitness P (S.image loc) (fun i => ((paths i).map loc).toFinset) n B := by
  obtain ⟨Y,sub,bad⟩ := hard
  refine ⟨Y.image loc,image_mono _ sub,?_⟩
  intro c
  obtain ⟨i,hi,lb⟩ := bad (c ∘ loc)
  refine ⟨i,hi,?_⟩
  have eq : linearAnswer (Y.image loc) ((paths i).map loc).toFinset c =
      linearAnswer Y (paths i).toFinset (c ∘ loc) := by
    unfold linearAnswer
    rw [sum_image (fun _ hx _ hy => draw.inj (sub hx) (sub hy))]
    apply sum_congr rfl
    intro x hx
    have same : loc x ∈ ((paths i).map loc).toFinset ↔ x ∈ (paths i).toFinset := by
      simp only [List.mem_toFinset,List.mem_map]
      constructor
      · rintro ⟨y,hy,eq⟩
        have yx := draw.inj (inside _ hi (List.mem_toFinset.mpr hy)) (sub hx) eq
        exact yx ▸ hy
      · exact fun h => ⟨x,h,rfl⟩
    simp only [incidence,same,Function.comp_apply]
  rwa [eq]

/-- Properties guaranteed for a designated set of shortest paths. The
vertex domain consists of the finite subset K of sites. -/
def Result (R : Type*) [Field R] [LinearOrder R] (ψ : ℕ → R) (E : Finset Edge)
    (P : Finset I) (paths : I → List Node) (S : Finset Node) (D n B : ℕ) :=
  ∃ (C : Finset R) (loc : Node → Site C) (K : Finset (Site C)) (W : R)
    (Q : I → List (Site C)),
    placed ψ S loc ∧ S.image loc ⊆ K ∧ Plane E ψ K ∧
    K.card ≤ S.card + S.card * (D+1)*((2*D+1)*(D+1)) ∧
    0 < W ∧ (∀ u v, compressed E ψ K u v → 0 < tariff W u v) ∧
    (∀ u v : Site C, tariff W u v = tariff W v u) ∧
    (∀ i ∈ P, ∃ s t, uniqueSimple (compressed E ψ K) (tariff W) s t (Q i) ∧
      retain (S.image loc) (Q i) = (paths i).map loc ∧ (Q i).toFinset ⊆ K ∧
      (Q i).IsChain (fun u v => level u < level v)) ∧
    lowerWitness P K (fun i => (Q i).toFinset) n B

theorem realize {E : Finset Edge} {D n B : ℕ}
    (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D)
    (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i))
    (hard : lowerWitness P S (fun i => (paths i).toFinset) n B) :
    Result R ψ E P paths S D n B := by
  obtain ⟨C,loc,K,draw,sub,plane,size⟩ := make_drawing ψ S D E valid
  have source : ∀ i ∈ P, ∃ b s t, s ∈ S.image loc ∧
      route (sourceStep (S.image loc) E ψ b) s t ((paths i).map loc) := by
    intro i hi
    obtain ⟨b,s,t,h⟩ := rows i hi
    have hs : s ∈ paths i := by
      obtain ⟨p,e⟩ := List.head?_eq_some_iff.mp h.1
      rw [e]
      simp
    refine ⟨b,loc s,loc t,mem_image_of_mem _ (inside _ hi (List.mem_toFinset.mpr hs)),?_,?_,?_⟩
    · rw [List.head?_map,h.1]; rfl
    · rw [List.getLast?_map,h.2.1]; rfl
    exact (List.isChain_map _).mpr (h.2.2.imp (fun {_ _} e => draw.step e))
  obtain ⟨W,Q,hW,pos,hQ,bad⟩ :=
    family P (fun i => (paths i).map loc) draw.integral sub source (move_columns draw inside hard)
  exact ⟨C,loc,K,W,Q,draw,sub,plane,size,hW,pos,tariff_symm W,hQ,bad⟩

theorem planar_six_one (ext : LarsenTrace.{0,v}) {E : Finset Edge} {D L M : ℕ}
    (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i))
    (h : LayeredInput P S (fun i => (paths i).toFinset) Prod.fst L M)
    (j A F : ℕ) (size : L ≤ 2^j) (many : S.card * (j+1) ≤ P.card)
    (degree : S.card * M ≤ A * (P.card * L))
    (scale : S.card ≤ (F*L)^2) (pPos : 0 < P.card) (len : 0 < L) :
    Result R ψ E P paths S D S.card (F^2 * (24*(A+2))^4) :=
  realize valid h.inside rows
    (layered_five_one ext h j A F size many degree scale pPos len)

end PathDiscrepancy.Grid
