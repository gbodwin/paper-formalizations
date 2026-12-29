import RestrictNet
namespace BH.Source
open BH.Sample Finset
open BH.Chains (extend at_pos)
open Classical

theorem chain_single {V : Type} {G : Network V} (s : Single G) (K : ℕ) : Single (chain G K) := by
  rintro x y c d (⟨_,a,e⟩|⟨_,b,e⟩) (⟨_,f,g⟩|⟨_,j,g⟩)
  · exact e.trans g.symm
  · omega
  · omega
  exact s e g

def GridFamily (n p L b : ℕ) (plain : Bool) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Network V) (h : V → ℕ)
    (I : Finset Label) (P : Label → ℕ → V),
    Fintype.card V = n ∧ I.card = p ∧ Nonneg G ∧ Single G ∧ Increases G h ∧
    (∀ v, h v < L) ∧
    (∀ a ∈ I, Rigid G (L-1) (P a) ∧ (∀ i < L, h (P a i) = i)) ∧
    (plain = true → ZeroNet G ∧ ∀ a ∈ I, UniqueArc G (L-1) (P a)) ∧
    Set.InjOn (fun a => (P a 0,P a (L-1))) I ∧
    (∀ x s, s < L → ∀ T ⊆ I, (∀ j ∈ T, P j s = x) → T.card ≤ b) ∧
    ∀ x y s z, 0 < z → s+z < L → ∀ T ⊆ I,
      (∀ j ∈ T, P j s = x ∧ P j (s+z) = y) → T.card*z ≤ L

variable {A : Layers} {m : ℕ} {F : Step} {I : Finset Label} {b : ℕ}

theorem expand_grid (base : Basis A m F I b) (hm : 1 ≤ m) (nn : Nonneg (net A m))
    {S : Finset Point} (dom : Domain A S) 
    (plain : Bool) (simple : plain = true → ZeroNet (net A m))
    (K n p : ℕ) (small : K = 0 ∨ b ≤ m+1) (hp : 1 ≤ p) (take : p ≤ I.card)
    (fit : (K+1)*(m+1)*S.card ≤ n) :
    GridFamily n p ((K+1)*(m+1)) b plain := by
  let G := chain (net A m) K
  let T := (range (m+1) ×ˢ S) ×ˢ (univ : Finset (Fin (K+1)))
  let H := fun x : Label × Fin (K+1) => (K+1)*x.1.1 + x.2.val
  let P := fun a => node (track F a)
  let D := fun a => extend K (P a)
  let L := (K+1)*(m+1)
  have eq : L-1 = (K+1)*m+K := by unfold L;rw [Nat.mul_add,Nat.mul_one];omega
  have stable : Stable G T := by
    rintro x y w (⟨e,_,_⟩|⟨_,_,e⟩) hx
    · exact mem_product.mpr ⟨e ▸ (mem_product.mp hx).1,mem_univ _⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      (by rw [e.1];exact Nat.succ_lt_succ e.2.1), (dom _).mp e.2.2.2.1⟩,mem_univ _⟩
  have bound (x) (hx : x ∈ T) : H x < L := by
    have h := mem_range.mp (mem_product.mp (mem_product.mp hx).1).1
    have u := Nat.mul_le_mul_left (K+1) h
    change (K+1)*(x.1.1+1) ≤ L at u
    rw [Nat.mul_add,Nat.mul_one] at u
    unfold H
    omega
  have dr (a) (ha : a ∈ I) : Rigid G (L-1) (D a) := by
    rw [eq]
    exact unique K (base.1 a ha)
  have mem (a) (ha : a ∈ I) (i) (hi : i < L) : D a i ∈ T := by
    induction i with
    | zero =>
      obtain ⟨_,e⟩ := (base.1 a ha).1 0 hm
      have hh : track F a 0 ∈ S := (dom _).mp e.2.2.1
      simp [D,P,extend,node,T,hh]
    | succ i ih =>
      obtain ⟨_,e⟩ := (dr a ha).1 i (by omega)
      exact stable e (ih (by omega))
  have size : T.card ≤ n := by
    simp only [T,card_product,card_range,card_univ,Fintype.card_fin]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using fit
  obtain ⟨a,ha⟩ := card_pos.mp (hp.trans take)
  have pos : 0 < L := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨W,inst,cnt,⟨f⟩⟩ := realize_n (S:=T) ⟨_,mem a ha 0 pos⟩ n size
  obtain ⟨J,sub,card⟩ := exists_subset_card_eq take
  let Q := fun a i => f.put (D a i)
  let height := fun v => if f.back v ∈ T then H (f.back v) else 0
  have back (a) (ha : a ∈ I) (i) (hi : i < L) : f.back (Q a i) = D a i := f.left _ (mem a ha i hi)
  have rg (a) (ha : a ∈ I) : Rigid (f.network G) (L-1) (Q a) :=
    f.rigid stable (fun i h => mem a ha i (by omega)) (dr a ha)
  have liftEq (a) (ha : a ∈ I) (i) (hi : i < L) (x : W) (e : Q a i = x) :
      D a i = f.back x := (back a ha i hi).symm.trans (congrArg f.back e)
  have loads :
      (∀ x s, s < L → ∀ U ⊆ I, (∀ j ∈ U, D j s = x) → U.card ≤ b) ∧
      ∀ x y s z, 0 < z → s+z < L → ∀ U ⊆ I,
        (∀ j ∈ U, D j s = x ∧ D j (s+z) = y) → U.card*z ≤ L := by
    rcases small with rfl|small
    · simp only [L,zero_add,one_mul,D,extend,Nat.div_one]
      constructor
      · intro x s hs U sub' hit
        exact base.2.2.1 x.1 s hs U sub' (fun j hj => congrArg Prod.fst (hit j hj))
      intro x y s z hz far U sub' hit
      by_cases many : 1 < U.card
      · have ub := base.2.2.2 x.1 y.1 s z hz far U sub' many (fun j hj =>
          ⟨congrArg Prod.fst (hit j hj).1,congrArg Prod.fst (hit j hj).2⟩)
        exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans ub
      exact (Nat.mul_le_mul_right z (le_of_not_gt many)).trans (by rw [one_mul];omega)
    exact Chains.expanded_load K base.2.2 small
  refine ⟨W,inst,f.network G,height,J,Q,cnt,card,f.nn (chain_nn nn),
    f.single (chain_single (net_single _ _) _),?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y c e
    have up : Increases G H := chain_up (net_up A m)
    simp only [height,e.2.2.1,e.2.2.2.1,↓reduceIte]
    exact up e.2.2.2.2
  · intro v
    unfold height
    split
    · exact bound _ (by assumption)
    exact pos
  · intro j hj
    refine ⟨rg j (sub hj),?_⟩
    intro i hi
    change i < L at hi
    simp only [height,back j (sub hj) i hi,mem j (sub hj) i hi,↓reduceIte]
    exact Nat.div_add_mod i (K+1)
  · intro pl
    have zero := f.zero (chain_zero (K:=K) (simple pl))
    exact ⟨zero,fun j hj => unique_arc (rg j (sub hj)) zero⟩
  · intro c hc d hd e
    have st := congrArg f.back (congrArg Prod.fst e)
    have en := congrArg f.back (congrArg Prod.snd e)
    change f.back (Q c 0) = f.back (Q d 0) at st
    change f.back (Q c (L-1)) = f.back (Q d (L-1)) at en
    rw [back c (sub hc) _ pos,back d (sub hd) _ pos] at st
    have l : L-1 < L := by omega
    rw [back c (sub hc) _ l,back d (sub hd) _ l,eq] at en
    have endeq (j : Label) : D j ((K+1)*m+K) = (P j m,Fin.last K) := at_pos _ _ _ (Fin.last K)
    rw [endeq,endeq] at en
    apply base.2.1 (sub hc) (sub hd)
    exact Prod.ext (by simpa [D,extend,P,node,ends] using congrArg (fun x => x.1.2) st)
      (congrArg (fun x => x.1.2) en)
  · intro x s hs U sub' hit
    exact loads.1 (f.back x) s hs U (sub'.trans sub) (fun j hj =>
      liftEq j (sub (sub' hj)) s hs x (hit j hj))
  intro x y s z hz far U sub' hit
  exact loads.2 (f.back x) (f.back y) s z hz far U (sub'.trans sub) (fun j hj =>
    ⟨liftEq j (sub (sub' hj)) s (lt_of_le_of_lt (Nat.le_add_right _ _) far) x (hit j hj).1,
      liftEq j (sub (sub' hj)) _ far y (hit j hj).2⟩)
end BH.Source
