import PathDiscrepancy.Mechanism
import PathDiscrepancy.Both

/-! Finite versions of the approved corrections to 9.1 and D.1.
The obstruction is on a constructed graph and for restricted privacy
parameters. The factor r*k is the conversion loss of [53]. -/
namespace PathDiscrepancy.Ordered
open Finset Reconstruction
universe u v
variable {V : Type u} {I : Type v} {R Ω : Type*}
variable [DecidableEq V] [Fintype V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Finset I} {l : V → ℕ} {G : Finset (V × V)} {w : V → V → R}
variable {a δ s : R} {n B r k d : ℕ}

abbrev topology (l : V → ℕ) := splitEdges univ univ l

def PrivateLower (E : Events Ω) (l : V → ℕ) (a δ s : R) (d : ℕ) : Prop :=
  (∀ x y, Reach (graph univ l) x y) ∧
  (¬ Feasible E (topology l) (distance (topology l)) a δ s d) ∧
  ∃ (pubWeight : V × Bool → V × Bool → R) (T : V × Bool → V × Bool → List (V × Bool)),
    (∀ x y, graph univ l x y → 0 < pubWeight x y) ∧
    (∀ x y, pubWeight x y = pubWeight y x) ∧
    (∀ x y, uniqueSimple (graph univ l) pubWeight x y (T x y)) ∧
    ¬ Feasible E (topology l) (rangeSum T) a δ s d

theorem privacy_transfer (E : Events Ω) (params : Regime a δ s k d)
    (pos : ∀ x y, baseAdj G l x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (varies : ∃ u v, l u ≠ l v) (p : I → List V)
    (designated : ∀ i ∈ P, along G l (p i) ∧
      ∃ x y, uniqueSimple (baseAdj G l) w x y (p i))
    (hard : lowerWitness P univ (fun i => (p i).toFinset) n B)
    (size : Fintype.card V < 2^r) (loss : B * (r*k*d)^4 < n) :
    PrivateLower E l a δ s d := by
  obtain ⟨Y,_,sep⟩ := separated (hard.partial_obstruction params.pos
    (by simpa using size : (univ : Finset V).card < 2^r) loss)
  have hsep : Separated P (fun i => (p i).toFinset) Y k d := sep
  obtain ⟨f,pf,sf,hf⟩ := full_levels pos sym
  have conn := levels_connected varies
  have positive : ∀ x y, baseAdj univ l x y → 0 < f x y := fun x y _ => pf x y
  have inc : ∀ i ∈ P, along univ l (p i) := by
    intro i hi
    exact List.IsChain.imp (fun {x y} h => ⟨mem_univ _,h.2⟩) (designated i hi).1
  refine ⟨connected_split conn,?_,?_⟩
  · obtain ⟨c,hc,h⟩ := apsd univ l f positive
    let W := fun x y => c * f x y
    have sw : ∀ x y, W x y = W y x := fun x y => congrArg (c * ·) (sf x y)
    refine impossible _ E params hsep W (fun x y => (mul_pos hc (pf x y)).le) ?_
    intro i hi
    obtain ⟨x,y,usp⟩ := (designated i hi).2
    refine ⟨(x,false),(y,true),c * cost f (p i),?_⟩
    intro bits
    obtain ⟨path,eq,minim⟩ :=
      h univ Y bits x y (p i) (subset_univ _) (inc i hi) (hf x y _ usp)
    unfold distance
    rw [edge_datum sw]
    exact ⟨⟨lift (p i),path.1,eq⟩,fun q hq => eq ▸ minim q hq⟩
  obtain ⟨pubWeight,T,hp,hs,ht,keep⟩ := all_split positive sf conn
  refine ⟨pubWeight,T,hp,hs,ht,impossible _ E params hsep (fun _ _ => 0) (fun _ _ => le_rfl) ?_⟩
  intro i hi
  obtain ⟨x,y,usp⟩ := (designated i hi).2
  refine ⟨(x,false),(y,true),0,?_⟩
  intro bits
  unfold rangeSum
  rw [edge_datum (fun _ _ => rfl),keep x y _ (inc i hi) (hf x y _ usp),zero_add]
  exact asrq Y bits _ usp.2.1

theorem layered_privacy (ext : LarsenTrace.{u,v}) (E : Events Ω)
    (params : Regime a δ s k d)
    (pos : ∀ x y, baseAdj G l x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (p : I → List V)
    (designated : ∀ i ∈ P, along G l (p i) ∧
      ∃ x y, uniqueSimple (baseAdj G l) w x y (p i))
    {L D : ℕ} (h : LayeredInput P univ (fun i => (p i).toFinset) l L D)
    (j C F : ℕ) (size : L ≤ 2^j) (many : Fintype.card V * (j+1) ≤ P.card)
    (degree : Fintype.card V * D ≤ C * (P.card * L))
    (scale : Fintype.card V ≤ (F*L)^2) (pPos : 0 < P.card) (len : 1 < L)
    (bits : Fintype.card V < 2^r)
    (loss : F^2 * (24*(C+2))^4 * (r*k*d)^4 < Fintype.card V) :
    PrivateLower E l a δ s d := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pPos
  have non : 1 < (p i).toFinset.card := (h.length i hi).symm ▸ len
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp non
  have diff : l x ≠ l y := fun e => ne (h.inj i hi x hx y hy e)
  have lb := layered_five_one ext h j C F size (by simpa using many)
    (by simpa using degree) (by simpa using scale) pPos (by omega)
  rw [card_univ] at lb
  exact privacy_transfer E params pos sym ⟨x,y,diff⟩ p designated lb bits loss

end PathDiscrepancy.Ordered
