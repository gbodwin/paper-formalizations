import PathDiscrepancy.CrossConnect
import PathDiscrepancy.Tables

/-! The finite support of a compressed drawing is now the entire vertex
type. The split uses only its drawn edges. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {E : Finset Edge} {ψ : ℕ → R}

noncomputable def links (E : Finset Edge) (ψ : ℕ → R) (K : Finset (Site C)) :
    Finset (K × K) := by
  classical
  exact univ.filter (fun e => segment E ψ (· ∈ K) e.1.val e.2.val)

def index (K : Finset (Site C)) (v : K) := level v.val

omit [IsStrictOrderedRing R] in
theorem forward_link (u v : K) : (u,v) ∈ links E ψ K ↔ segment E ψ (· ∈ K) u.val v.val := by
  classical
  simp [links]

omit [IsStrictOrderedRing R] in
theorem link_level {u v : K} (h : (u,v) ∈ links E ψ K) : index K u < index K v := by
  obtain ⟨_,_,span,_⟩ := (forward_link u v).mp h
  exact rank_strict u.val.1.property span.2.1

omit [IsStrictOrderedRing R] in
theorem link_iff (u v : K) :
    baseAdj (links E ψ K) (index K) u v ↔ compressed E ψ K u.val v.val := by
  constructor
  · rintro (h|h)
    · exact .inl ((forward_link _ _).mp h.1)
    · exact .inr ((forward_link _ _).mp h.1)
  rintro (h|h)
  · have m := (forward_link _ _).mpr h
    exact .inl ⟨m,link_level m⟩
  · have m := (forward_link _ _).mpr h
    exact .inr ⟨m,link_level m⟩

variable {I : Type*} {P : Finset I} {n B : ℕ} {paths : I → List Node}

theorem on_board {S : Finset Node} {loc : Node → Site C}
    (draw : placed ψ S loc) (sub : S.image loc ⊆ K) (plan : Plane E ψ K)
    (conn : ∀ u ∈ K, ∀ v ∈ K, Reach (compressed E ψ K) u v)
    (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i))
    (hard : lowerWitness P S (fun i => (paths i).toFinset) n B) :
    BaseTable R (links E ψ K) (index K) n B ∧
    SplitTable R (links E ψ K) (index K) n B := by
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
  obtain ⟨W,Q,_,pos,hQ,bad⟩ :=
    family P (fun i => (paths i).map loc) draw.integral sub source (move_columns draw inside hard)
  have ends : ∀ u v, compressed E ψ K u v → v ∈ K := by
    intro u v h
    rcases h with h|h
    · exact (plan.ends u v h).2.1
    exact (plan.ends v u h).1
  refine Domain.tables _ level link_iff ends pos (tariff_symm W) conn Q ?_ bad
  intro i hi
  obtain ⟨s,t,h,_,k,r⟩ := hQ i hi
  exact ⟨s,t,h,k,r⟩

def coefficient (U A g : ℕ) := 3*(U+1)^3*U^2*(24*(A+2))^4*g^8

theorem board_bound (ext : LarsenTrace.{0,0}) {U A : ℕ} (h : Input R U A n)
    (layers : 1 < h.L) (unit : 1 ≤ h.D) :
    ∃ (C : Finset R) (K : Finset (Site C)),
      n ≤ K.card ∧ 2^(h.g-1) ≤ K.card ∧ Plane (lattice h.L h.m h.D) h.ψ K ∧
      BaseTable R (links (lattice h.L h.m h.D) h.ψ K) (index K) K.card (coefficient U A h.g) ∧
      SplitTable R (links (lattice h.L h.m h.D) h.ψ K) (index K) K.card (coefficient U A h.g) := by
  obtain ⟨C,loc,K,draw,sub,plan,bound,conn⟩ := lattice_drawing h.ψ _ h.m _ layers unit
  have lo := card_le_card sub
  rw [card_image_of_injOn draw.inj,count_nodes] at lo
  refine ⟨C,K,h.big.trans lo,h.log.trans lo,plan,on_board draw sub plan conn
    h.layered.inside h.routes ?_⟩
  obtain ⟨Y,hy,low⟩ := layered_five_one ext h.layered h.k A h.F h.size
    (by rw [count_nodes]; exact h.many) (by rw [count_nodes]; exact h.degree)
    (by rw [count_nodes]; exact h.scale) h.pos h.len
  refine ⟨Y,hy,fun c => ?_⟩
  obtain ⟨i,hi,lb⟩ := low c
  rw [count_nodes] at lb
  exact ⟨i,hi,rate_conversion bound h.gp h.rise h.layers lb⟩

end PathDiscrepancy.Grid
