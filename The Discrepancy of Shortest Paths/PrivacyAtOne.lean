import PathDiscrepancy.PrivateFamily
import PathDiscrepancy.RankInput

/-! §10, p. 33. A second specialization of the checked reconstructionThree
argument. Allow exp(ε) up to 3 by requiring k s ≥ 8. Carry this
change through the ordered reduction without changing the earlier
theorems or their parameters. -/
namespace PathDiscrepancy
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem privacy_constantsThree {n m k success delta mult : R}
    (hn : 0 < n) (hk : 1 ≤ k) (hk' : k ≤ n) (hm : 0 ≤ m)
    (rad : k*m < n) (prob : success ≤ 1)
    (scale : 8 ≤ k*success) (privacy : k*delta ≤ 1) (eps : mult ≤ 3) :
    mult * (m+1) + n*delta < (n-m)*success := by
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  apply lt_of_mul_lt_mul_left _ kp.le
  have e := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right eps (by linarith : 0 ≤ m+1)) kp.le
  have d := mul_le_mul_of_nonneg_left privacy hn.le
  have s := mul_le_mul_of_nonneg_left scale hn.le
  have z := mul_le_mul_of_nonneg_left prob (mul_nonneg kp.le hm)
  linarith

end PathDiscrepancy
namespace PathDiscrepancy.Reconstruction
open Finset
variable {V Ω R : Type*} [Fintype V] [DecidableEq V] {E : Events Ω}
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem reconstructionThree (μ : Word V → Prob E R) (A : Word V → Set Ω) (k : ℕ) (a δ s : R)
    (meas : ∀ x, E.ok (A x)) (success : ∀ x, s ≤ (μ x).val (A x))
    (dp : ∀ x i B, E.ok B → (μ x).val B ≤ a * (μ (flip i x)).val B + δ)
    (close : ∀ x y o, o ∈ A x → o ∈ A y → k * (wrong x y).card < Fintype.card V)
    (hk : 0 < k) (hn : k ≤ Fintype.card V) (ha : 0 ≤ a) (eps : a ≤ 3)
    (prob : s ≤ 1) (scale : 8 ≤ (k:R)*s) (privacy : (k:R)*δ ≤ 1) : False := by
  obtain ⟨m,hm,rad,h⟩ := radius hk hn
  refine no_release μ A m a δ s meas success dp
    (fun x y o hx hy => h _ (close x y o hx hy)) ha hm ?_
  apply privacy_constantsThree (k := (k:R)) _ _ _ (Nat.cast_nonneg _) _ prob scale privacy eps
  · exact Nat.cast_pos.mpr (hk.trans_le hn)
  · simpa using (Nat.cast_le (α := R)).mpr (show 1 ≤ k from hk)
  · exact Nat.cast_le.mpr hn
  · rw [← Nat.cast_mul]
    exact Nat.cast_lt.mpr rad

end PathDiscrepancy.Reconstruction
namespace PathDiscrepancy.Reconstruction
open Finset
variable {V I : Type*} [DecidableEq V]

variable {Ω R : Type*} {E : Events Ω}
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Arbitrary output laws. The good event may guarantee accuracy on many
more rows than are needed here. The estimator cannot depend on the input. -/
theorem no_linearThree {P : Finset I} {row : I → Finset V} {Y : Finset V} {k d : ℕ}
    (sep : Separated P row Y k d) (hk : 0 < k) (large : k ≤ d)
    (μ : Word V → Prob E R) (A : Word V → Set Ω) (out : Ω → I → R)
    (a δ s : R) (ha : 0 ≤ a) (eps : a ≤ 3) (prob : s ≤ 1)
    (scale : 8 ≤ (k:R)*s) (privacy : (k:R)*δ ≤ 1)
    (dp : ∀ x i B, E.ok B → (μ x).val B ≤ a * (μ (flip i x)).val B + δ)
    (meas : ∀ x, E.ok (A x)) (success : ∀ x, s ≤ (μ x).val (A x))
    (accurate : ∀ x o, o ∈ A x → ∀ i ∈ P, 2 * |(query Y (row i) x : R) - out o i| ≤ (d : R)) :
    False := by
  have bits : k ≤ Fintype.card Y := by
    rw [Fintype.card_coe]
    exact large.trans (many_bits sep hk).le
  refine reconstructionThree (fun x => μ (pad Y x)) (fun x => A (pad Y x)) k a δ s
    (fun x => meas _) (fun x => success _) ?_ ?_ hk bits ha eps prob scale privacy
  · intro x i B h
    rw [pad_flip]
    exact dp _ _ _ h
  · intro x y o hx hy
    rw [Fintype.card_coe,wrong_card]
    exact decode_close sep _ _ (out o) (accurate _ _ hx) (accurate _ _ hy)

end PathDiscrepancy.Reconstruction
namespace PathDiscrepancy.Ordered
open Finset Reconstruction
variable {V I Ω R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure RegimeThree (a δ s : R) (k d : ℕ) : Prop where
  pos : 0 < k
  size : k ≤ d
  mult : 0 ≤ a
  eps : a ≤ 3
  prob : s ≤ 1
  scale : 8 ≤ (k:R)*s
  privacy : (k:R)*δ ≤ 1

variable [DecidableEq V]

theorem impossibleThree (H : Finset (V × V)) {F : Answer V R} (E : Events Ω)
    {a δ s : R} {k d : ℕ} (params : RegimeThree a δ s k d)
    {P : Finset I} {rows : I → Finset V} {Y : Finset V} (sep : Separated P rows Y k d)
    (w : V → V → R) (nn : ∀ u v, 0 ≤ w u v)
    (encoded : ∀ i ∈ P, ∃ (u v : V × Bool) (b : R), ∀ x,
      F (datum w Y x) u v (b + (query Y (rows i) x : R))) :
    ¬ Feasible E H F a δ s d := by
  classical
  rintro ⟨μ,out,dp,ok⟩
  let z := fun x => datum w Y x
  have nz : ∀ x, valid H (z x) := fun x => datum_valid_of nn _ x (bit_nn _ x) H
  choose A hm hs hacc using fun x => ok (z x) (nz x)
  choose u v b hf using encoded
  let estimate := fun o i => if h : i ∈ P then out o (u i h) (v i h) - b i h else 0
  refine no_linearThree sep params.pos params.size (fun x => μ (z x)) A estimate
    a δ s params.mult params.eps params.prob params.scale params.privacy ?_ hm hs ?_
  · intro x i B hB
    exact dp _ _ ⟨nz x,nz _,adjacent H w Y x i⟩ B hB
  intro x o ho i hi
  have acc := hacc x o ho _ _ _ (hf i hi x)
  rw [show estimate o i = out o (u i hi) (v i hi) - b i hi by simp [estimate,hi]]
  rw [show (query Y (rows i) x : R) - (out o (u i hi) (v i hi) - b i hi) =
      b i hi + (query Y (rows i) x : R) - out o (u i hi) (v i hi) by ring]
  exact acc

end PathDiscrepancy.Ordered
namespace PathDiscrepancy.Ordered
open Finset Reconstruction
universe u v
variable {V : Type u} {I : Type v} {R Ω : Type*}
variable [DecidableEq V] [Fintype V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Finset I} {l : V → ℕ} {G : Finset (V × V)} {w : V → V → R}
variable {a δ s : R} {n B r k d : ℕ}

theorem privacy_transferThree (E : Events Ω) (params : RegimeThree a δ s k d)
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
    refine impossibleThree _ E params hsep W (fun x y => (mul_pos hc (pf x y)).le) ?_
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
  refine ⟨pubWeight,T,hp,hs,ht,impossibleThree _ E params hsep (fun _ _ => 0) (fun _ _ => le_rfl) ?_⟩
  intro i hi
  obtain ⟨x,y,usp⟩ := (designated i hi).2
  refine ⟨(x,false),(y,true),0,?_⟩
  intro bits
  unfold rangeSum
  rw [edge_datum (fun _ _ => rfl),keep x y _ (inc i hi) (hf x y _ usp),zero_add]
  exact asrq Y bits _ usp.2.1

end PathDiscrepancy.Ordered
namespace PathDiscrepancy.Ordered
open Finset Reconstruction
variable {V R : Type*} [DecidableEq V] [Fintype V] [Field R] [LinearOrder R]
def ObstructionThree {Ω : Type*} (R : Type*) [Field R] [LinearOrder R] (l : V → ℕ) (n B : ℕ) :=
  ∀ (E : Events Ω) (a δ s : R) (k d j : ℕ), RegimeThree a δ s k d →
    Fintype.card V < 2^j → B * (j*k*d)^4 < n → PrivateLower E l a δ s d

end PathDiscrepancy.Ordered

namespace PathDiscrepancy.Domain
open Ordered Finset
variable {V I : Type*} [DecidableEq V] {K : Finset V}
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Finset I} {n B : ℕ} {a : V → V → Prop} {w : V → V → R}
variable {Ω : Type*}

theorem obstructionThree (G : Finset (K × K)) (l : V → ℕ)
    (edge : ∀ u v : K, baseAdj G (fun x => l x) u v ↔ a u v)
    (pos : ∀ u v, a u v → 0 < w u v) (sym : ∀ u v, w u v = w v u)
    (varies : ∃ u v : K, l u ≠ l v)
    (p : I → List V) (selected : ∀ i ∈ P, ∃ s t, uniqueSimple a w s t (p i) ∧
      (p i).toFinset ⊆ K ∧ (p i).IsChain (fun x y => l x < l y))
    (hard : lowerWitness P K (fun i => (p i).toFinset) n B) :
    ObstructionThree (Ω := Ω) R (fun x : K => l x) n B := by
  classical
  have ex : ∀ i ∈ P, ∃ q : List K, q.map Subtype.val = p i := by
    intro i hi
    obtain ⟨_,_,_,sub,_⟩ := selected _ hi
    exact represent _ sub
  choose! q hq using ex
  intro E mul δ s k d j params size loss
  refine privacy_transferThree E params (G := G) (w := fun x y : K => w x y)
    (fun x y h => pos _ _ ((edge _ _).mp h)) (fun _ _ => sym _ _) varies
    q ?_ (restriction p q hq hard) size loss
  intro i hi
  obtain ⟨_,_,h,_,inc⟩ := selected _ hi
  obtain ⟨s,t,g⟩ := included edge h (hq _ hi)
  rw [← hq i hi] at inc
  exact ⟨chain_along g.1.2.2 ((List.isChain_map (R := fun x y => l x < l y) Subtype.val).mp inc),s,t,g⟩

end PathDiscrepancy.Domain
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {E : Finset Edge} {ψ : ℕ → R}
variable {I : Type*} {P : Finset I} {n B : ℕ} {paths : I → List Node}

variable {Ω : Type*}
theorem original_obstructionThree {S : Finset Node} {loc : Node → Site C}
    (draw : placed ψ S loc) (sub : S.image loc ⊆ K)
    (diff : ∃ u v : K, level u.val ≠ level v.val)
    (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i))
    (hard : lowerWitness P S (fun i => (paths i).toFinset) n B) :
    ObstructionThree (Ω := Ω) R (index K) n B := by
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
  refine Domain.obstructionThree _ level link_iff pos (tariff_symm W) diff Q ?_ bad
  intro i hi
  obtain ⟨s,t,h,_,k,r⟩ := hQ i hi
  exact ⟨s,t,h,k,r⟩


theorem Input.obstructionThree (ext : LarsenTrace.{0,0}) (h : Input R 1048576 2 n)
    (layers : 1 < h.L) :
    ∃ (C : Finset R) (K : Finset (Site C)),
      K.card = h.L*h.m ∧
      ObstructionThree (Ω := Ω) R (index K) K.card (2^68*h.g^2) := by
  let S := nodes h.L h.m
  obtain ⟨C,loc,_,draw,_,_,_⟩ := make_drawing h.ψ S 0 ∅ (by simp)
  let K := S.image loc
  have card : K.card = h.L*h.m := (card_image_of_injOn draw.inj).trans (count_nodes _ _)
  have diff : ∃ u v : K, level u.val ≠ level v.val := by
    obtain ⟨i,hi⟩ := card_pos.mp h.pos
    have pos := h.starts i hi
    have z : (0,0) ∈ S := mem_nodes.mpr ⟨h.len,by dsimp; omega⟩
    have o : (1,0) ∈ S := mem_nodes.mpr ⟨layers,by dsimp; omega⟩
    have l : (loc (0,0)).1.val = (0:ℕ) := congrArg (@Prod.fst R R) (draw _ z)
    have r : (loc (1,0)).1.val = (1:ℕ) := congrArg (@Prod.fst R R) (draw _ o)
    refine ⟨⟨_,mem_image_of_mem _ z⟩,⟨_,mem_image_of_mem _ o⟩,?_⟩
    exact (rank_strict (loc (0,0)).1.property
      (show (loc (0,0)).1.val < (loc (1,0)).1.val by simp [l,r])).ne
  have old := layered_five_one ext h.layered h.k 2 h.F h.size
    (by rw [count_nodes]; exact h.many) (by rw [count_nodes]; exact h.degree)
    (by rw [count_nodes]; exact h.scale) h.pos h.len
  have cap : h.F^2 * (24*(2+2))^4 ≤ 2^68*h.g^2 := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.layers 2)).trans
    rw [mul_pow,show (1048576:ℕ)^2 * h.g^2 * (24*(2+2))^4 =
      (1048576^2 * (24*(2+2))^4)*h.g^2 by ring]
    exact Nat.mul_le_mul_right _ (by decide)
  have hard : lowerWitness h.P S (rows h.L h.j h.f) K.card (2^68*h.g^2) := by
    obtain ⟨Y,sub,bad⟩ := old
    refine ⟨Y,sub,fun c => ?_⟩
    obtain ⟨i,hi,lb⟩ := bad c
    rw [count_nodes] at lb
    rw [card]
    exact ⟨i,hi,lb.trans (Nat.mul_le_mul_right _ cap)⟩
  exact ⟨C,K,card,original_obstructionThree draw (Subset.refl _) diff h.layered.inside h.routes hard⟩

theorem privacy_familyThree (ext : LarsenTrace.{0,0}) (sampling : Sampling R) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (g : ℕ),
      n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧
      ObstructionThree (Ω := Ω) R (index K) K.card (2^68*g^2) := by
  obtain ⟨k,hk,⟨s⟩⟩ := sampling (max 32 n)
  have large : 32 ≤ k := by omega
  have size : n ≤ Dyadic.total k :=
    (show n ≤ k by omega).trans ((Nat.lt_two_pow_self).le.trans (Dyadic.logs large).1)
  obtain ⟨h,hl,_⟩ := Dyadic.sample_input large s size
  obtain ⟨C,K,card,bad⟩ := h.obstructionThree (Ω := Ω) ext hl
  exact ⟨C,K,h.g,card.symm ▸ h.big,h.gp,card.symm ▸ h.log,bad⟩

end PathDiscrepancy.Grid
namespace PathDiscrepancy.Grid
open Ordered Reconstruction Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Ω : Type*}

theorem private_familyThree (trace : LarsenTrace.{0,0}) (sampling : Sampling R)
    (E : Events Ω) (s : R) (k : ℕ) (pos : 0 < k) (prob : s ≤ 1)
    (scale : 8 ≤ (k:R)*s) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ k ≤ d ∧
      N ≤ 2^73*j^6*k^4*d^4 ∧
      ∀ a δ : R, 1 < a → a ≤ 3 → 0 < δ → (k:R)*δ ≤ 1 →
        PrivateLower E (index K) a δ s d := by
  obtain ⟨C,K,g,big,_,log,h⟩ := privacy_familyThree (Ω := Ω) trace sampling
    (max m (2^(3200+32*k^2)))
  have large := (le_max_right _ _).trans big
  have min := (le_max_left _ _).trans big
  obtain ⟨j,hj,lower,upper⟩ := bits large
  obtain ⟨d,kd,loss,rate⟩ := private_rate pos hj lower
  have card : Fintype.card (K × Bool) = 2*K.card := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm]
  have low : 2^j = 2 * 2^(j-1) := by
    conv => lhs; rw [show j = (j-1)+1 by omega,pow_succ,Nat.mul_comm]
  have high : 2^(j+1) = 2 * 2^j := by rw [pow_succ,Nat.mul_comm]
  refine ⟨C,K,j,d,?_⟩
  dsimp only
  rw [card]
  refine ⟨by omega,low.le.trans (Nat.mul_le_mul_left _ lower),
    (Nat.mul_lt_mul_of_pos_left upper (by decide : 0 < 2)).trans_eq high.symm,kd,?_,?_⟩
  · apply (Nat.mul_le_mul_left 2 rate).trans
    exact le_of_eq (by ring)
  intro a δ ha bound _ hd
  have gj : g ≤ j := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (log.trans_lt upper)
    omega
  exact h E a δ s k d j ⟨pos,kd,zero_le_one.trans ha.le,bound,prob,scale,hd⟩
    (by rw [Fintype.card_coe]; exact upper)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gj 2))).trans_lt loss)


theorem privacy_at_one (trace : LarsenTrace.{0,0}) (sampling : Sampling ℝ)
    (E : Events Ω) (m : ℕ) :
    ∃ (C : Finset ℝ) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ 12 ≤ d ∧
      N ≤ 2^73*j^6*12^4*d^4 ∧
      PrivateLower E (index K) (Real.exp 1) (1/(N:ℝ)) (2/3) d := by
  obtain ⟨C,K,j,d,n,l,u,h,rate,bad⟩ :=
    private_familyThree trace sampling E (2/3) 12 (by decide) (by norm_num) (by norm_num) (max 12 m)
  have big : (12:ℝ) ≤ (Fintype.card (K × Bool) : ℝ) := by
    exact_mod_cast ((le_max_left 12 m).trans n)
  have pos : (0:ℝ) < Fintype.card (K × Bool) := lt_of_lt_of_le (by norm_num) big
  have expBound : Real.exp 1 ≤ 3 := by
    apply (Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 2) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  refine ⟨C,K,j,d,(le_max_right 12 m).trans n,l,u,h,rate,bad _ _
    (Real.one_lt_exp_iff.mpr (by norm_num)) expBound (one_div_pos.mpr pos) ?_⟩
  rw [← mul_div_assoc,mul_one,div_le_iff₀ pos,one_mul]
  simpa using big

end PathDiscrepancy.Grid
