import PathDiscrepancy.PlanarMass
import PathDiscrepancy.DilateMass

namespace PathDiscrepancy.Grid
open Ordered Finset Window
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {loc : Node → Site C} {n k d c : ℕ}

theorem Input.graph_rate (ext : RMS.LarsenSpectral.{0,0,_} R) (h : Input R 1048576 2 n)
    (eq : h.L = 4*d) (exp : h.k = k) (fac : h.F = 1024*k) (pos : 0 < k)
    (draw : placed h.ψ (nodes h.L h.m) loc) (sub : (nodes h.L h.m).image loc ⊆ K)
    (conn : ∀ u ∈ K, ∀ v ∈ K, Reach (compressed (lattice h.L h.m h.D) h.ψ K) u v)
    (scale : K.card ≤ h.L*h.m*c) :
    splitLower R (links (lattice h.L h.m h.D) h.ψ K) (index K) ((2*c)^5*rmsLoss k) := by
  have card : Fintype.card (K × Bool) = 2*K.card := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm]
  have lo := card_le_card sub
  rw [card_image_of_injOn draw.inj,count_nodes] at lo
  have kn : 0 < Fintype.card (K × Bool) := by
    have p := Nat.two_pow_pos (h.g-1)
    have a := h.log
    omega
  have many : h.L*h.m*(k+1) ≤ h.P.card := by rw [← exp]; exact h.many
  have wide : h.L*h.m ≤ (1024*k*(4*d))^2 := by rw [← eq,← fac]; exact h.scale
  have bound : Fintype.card (K × Bool) ≤ h.L*h.m*(2*c) := by
    rw [card,mul_left_comm]
    exact Nat.mul_le_mul_left _ scale
  exact finish_split pos kn many wide bound (h.graph_mass ext eq exp draw sub conn)

def enlargement (k : ℕ) := 3*(1048576+1)^3*k^6

def SplitExample (R : Type*) [Field R] [LinearOrder R] (n k c : ℕ) (plane : Prop) : Prop :=
  ∃ (C : Finset R) (K : Finset (Site C)) (E : Finset Edge) (ψ : ℕ → R),
    n ≤ K.card ∧ 2^k ≤ K.card ∧ Fintype.card (K × Bool) = 2*K.card ∧
    (plane → DrawnSplit E ψ K) ∧
    (∀ u v, graph (links E ψ K) (index K) u v → u.2 ≠ v.2) ∧
    splitLower R (links E ψ K) (index K) ((2*c)^5*rmsLoss k)

theorem Input.drawn (ext : RMS.LarsenSpectral.{0,0,_} R) (h : Input R 1048576 2 n)
    (eq : h.L = 4*d) (exp : h.k = k) (fac : h.F = 1024*k) (lg : h.g = k)
    (unit : 1 ≤ h.D) (log : 2^k ≤ n) :
    SplitExample R n k (enlargement k) True ∧ SplitExample R n k 1 False := by
  have len := h.len
  have layers : 1 < h.L := by omega
  have pos : 0 < k := lg ▸ h.gp
  let S := nodes h.L h.m
  let E := lattice h.L h.m h.D
  constructor
  · obtain ⟨C,loc,K,draw,sub,plan,bound,conn⟩ := lattice_drawing h.ψ _ h.m _ layers unit
    have lo := card_le_card sub
    rw [card_image_of_injOn draw.inj,count_nodes] at lo
    have scale : K.card ≤ h.L*h.m*enlargement k := by
      rw [← lg]
      exact count_rate bound h.gp h.rise
    exact ⟨C,K,E,h.ψ,h.big.trans lo,log.trans (h.big.trans lo),
      by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm],
      fun _ => plan.split,bipartite _,h.graph_rate ext eq exp fac pos draw sub conn scale⟩
  obtain ⟨C,loc,_,draw,_,_,_⟩ := make_drawing h.ψ S 0 ∅ (by simp)
  let K := S.image loc
  have card : K.card = h.L*h.m := (card_image_of_injOn draw.inj).trans (count_nodes _ _)
  have conn : ∀ u ∈ K, ∀ v ∈ K, Reach (compressed E h.ψ K) u v := by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ((draw.originals (Subset.refl _) layers unit x hx).turn undirected).trans
      (draw.originals (Subset.refl _) layers unit y hy)
  have lo : n ≤ K.card := h.big.trans card.ge
  exact ⟨C,K,E,h.ψ,lo,log.trans lo,
    by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm],
    False.elim,bipartite _,h.graph_rate ext eq exp fac pos draw (Subset.refl _) conn (by simp [card])⟩

end PathDiscrepancy.Grid
