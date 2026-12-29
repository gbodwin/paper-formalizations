import VFTEmulators.Packing

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} {G H : Graph V} {W : Sym2 V → ℝ≥0∞} {F : Finset V}
  {x y z u v : V} {c : ℝ≥0∞}

theorem paid (hx : x ∉ F) (hy : y ∉ F) (g : Adj G x y) (h : Adj H x y)
    (le : W s(x,y) ≤ c) : cost G H (undirected W) F x y ≤ c :=
  (edge _ hx hy h).trans ((edge _ hx hy g).trans le)

theorem detour7 (hu : u ∉ F) (hv : v ∉ F) (link : u = v ∨ Adj H u v)
    (a : cost G H (undirected W) F x u ≤ c+c)
    (b : cost G H (undirected W) F v y ≤ c)
    (e : dist G (undirected W) F x y ≤ c) :
    cost G H (undirected W) F x y ≤ 7*c := by
  let D := dist G (undirected W) F
  have sym : ∀ x y, D x y = D y x := reverse_cost (fun _ _ => congrArg W Sym2.eq_swap) G
  have ux : D u x ≤ c+c := (sym u x).le.trans ((no_contraction ..).trans a)
  have yv : D y v ≤ c := (sym y v).le.trans ((no_contraction ..).trans b)
  have uv : dist H D F u v ≤ D u v := by
    rcases link with rfl | h
    · rw [self _ _ hu]; exact zero_le
    exact edge _ hu hv h
  have middle := uv.trans ((tri G _ F u x v).trans
    (add_le_add ux ((tri G _ F x y v).trans (add_le_add e yv))))
  refine (tri H D F x u y).trans ((add_le_add a
    ((tri H D F u v y).trans (add_le_add middle b))).trans_eq ?_)
  ring

variable [DecidableEq V] [Fintype V] {s f b r d : ℕ}
local notation "N" => Fintype.card V

def candidates (G : Graph V) (W : Sym2 V → ℝ≥0∞) (d : ℕ) (x : V) :=
  (nbr G x).filter fun a => x ∉ low G W d a

theorem candidate_cost (h : y ∈ candidates G W d x) (hz : z ∈ low G W d y) :
    W s(y,z) ≤ W s(x,y) := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact (cheap (mem_nbr.mp a).rev b hz).trans_eq (congrArg W Sym2.eq_swap)

theorem candidate_size (h : y ∈ candidates G W d x) : (low G W d y).card = d := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  have p := (cheapest (nbr G y) (undirected W y) d).choose_spec
  have lt := card_lt_card ((ssubset_iff_of_subset p.1).mpr
    ⟨x,mem_nbr.mpr (mem_nbr.mp a).rev,b⟩)
  have eq := p.2.1
  exact eq.trans (min_eq_left (by omega))

def centers (G : Graph V) (W : Sym2 V → ℝ≥0∞) (s f : ℕ) (x : V) :=
  (pack_exists (candidates G W (s+f+f) x) (low G W (s+f+f)) (undirected W x) (s+f) f).choose

def assigned (G : Graph V) (W : Sym2 V → ℝ≥0∞) (s f : ℕ) (x : V) :=
  (pack_exists (candidates G W (s+f+f) x) (low G W (s+f+f))
    (undirected W x) (s+f) f).choose_spec.choose

theorem plan (G : Graph V) (W : Sym2 V → ℝ≥0∞) (s f : ℕ) (x : V) :
    Packing (candidates G W (s+f+f) x) (low G W (s+f+f)) (undirected W x)
      (s+f) f (centers G W s f x) (assigned G W s f x) :=
  (pack_exists (candidates G W (s+f+f) x) (low G W (s+f+f))
    (undirected W x) (s+f) f).choose_spec.choose_spec

def sevenOutput (G : Graph V) (W : Sym2 V → ℝ≥0∞) (s f : ℕ) (w : Tape (V × V) b r) :=
  weighted G W (s+f+f) w ∪
    univ.biUnion fun x => (centers G W s f x).image fun a => s(x,a)

def sevenBoxes (G : Graph V) (W : Sym2 V → ℝ≥0∞) (s f : ℕ) (i : Index V f) :=
  reach2 (centers G W s f i.2.1) (assigned G W s f i.2.1) (decode i.1) ×ˢ
    (low G W (s+f+f) i.2.2 \ decode i.1)

theorem seven_good (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : 0 < f)
    (hs : N*f*(f+1) ≤ s^4) (w : Tape (V × V) (block N f s) r)
    (hw : w ∉ bad (block N f s) r (sevenBoxes G W s f)) :
    Emulator G (sevenOutput G W s f w) (undirected W) f 7 := by
  let H := sevenOutput G W s f w
  let d := s+f+f
  have take : ∀ a z, z ∈ low G W d a → Adj G a z ∧ Adj H a z := by
    intro a z h
    exact ⟨(kept h w).1,(kept h w).2.mono subset_union_left⟩
  apply of_edges (by decide)
  intro F hF x y hx hy e
  let c := W s(x,y)
  change cost G H (undirected W) F x y ≤ (↑(7 : ℕ))*c
  rw [Nat.cast_ofNat]
  have direct : Adj H x y → cost G H (undirected W) F x y ≤ 7*c :=
    fun he => (paid hx hy e he (le_refl c)).trans (le_mul_of_one_le_left zero_le (by norm_num))
  by_cases a : x ∈ low G W d y
  · exact direct (take y x a).2.rev
  have cand : y ∈ candidates G W d x := mem_filter.mpr ⟨mem_nbr.mpr e,a⟩
  have big := candidate_size cand
  have p := plan G W s f x
  have center : ∀ a ∈ centers G W s f x, Adj H x a := by
    intro a ha
    exact ⟨(mem_nbr.mp (mem_filter.mp (p.sub ha)).1).1,mem_union.mpr
      (.inr (mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨a,ha,rfl⟩⟩))⟩
  by_cases chosen : y ∈ centers G W s f x
  · exact direct (center _ chosen)
  have two : ∀ a ∈ centers G W s f x, a ∉ F → undirected W x a ≤ c →
      ∀ z ∈ low G W d a, z ∉ F → cost G H (undirected W) F x z ≤ c+c := by
    intro a ha af le z hz zf
    have g := mem_nbr.mp (mem_filter.mp (p.sub ha)).1
    exact (tri _ _ _ x a z).trans (add_le_add (paid hx af g (center a ha) le)
      (paid af zf (take a z hz).1 (take a z hz).2 ((candidate_cost (p.sub ha) hz).trans le)))
  have one : ∀ z ∈ low G W d y, z ∉ F → cost G H (undirected W) F z y ≤ c := by
    intro z hz zf
    exact paid zf hy (take y z hz).1.rev (take y z hz).2.rev
      ((congrArg W Sym2.eq_swap).le.trans (candidate_cost cand hz))
  rcases p.cover y cand chosen big.ge with ⟨full,lt⟩ | overlap
  · obtain ⟨code,rfl⟩ := encodable F hF
    let L := reach2 (centers G W s f x) (assigned G W s f x) (decode code)
    let R := low G W d y \ decode code
    have left : s*s ≤ L.card*(f+1) := reach2_size p full hF
    have right : s ≤ R.card := le_trans (by rw [big]; unfold d; omega)
      (le_card_sdiff (decode code) (low G W d y))
    have supply : N*f ≤ s*(L.card*R.card) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos f)
      refine hs.trans ?_
      calc
        _ = s*(s*s)*s := by ring
        _ ≤ s*(L.card*(f+1))*R.card := Nat.mul_le_mul (Nat.mul_le_mul_left s left) right
        _ = _ := by rw [Nat.succ_eq_add_one]; ring
    have enoughBox : Fintype.card (V × V) ≤
        block N f s * (sevenBoxes G W s f (code,x,y)).card := by
      rw [Fintype.card_prod,sevenBoxes,card_product]
      exact enough hf supply
    obtain ⟨i,hit⟩ := hits hw _ enoughBox
    obtain ⟨hitL,hitR⟩ := mem_product.mp hit
    obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hitL
    obtain ⟨aS,af⟩ := mem_sdiff.mp ha
    obtain ⟨zA,zf⟩ := mem_sdiff.mp hz
    obtain ⟨vR,vf⟩ := mem_sdiff.mp hitR
    refine detour7 zf vf ?_ (two a aS af (lt a aS) _ ((p.leaves _ aS).1 zA) zf)
      (one _ vR vf) (edge _ hx hy e)
    by_cases eq : (w i).1 = (w i).2
    · exact .inl eq
    exact .inr ⟨eq,mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩))))⟩
  · obtain ⟨a,ha,af,le,z,hz,zy,zf⟩ := overlap F hF
    apply (tri H _ _ x z y).trans
    apply (add_le_add (two _ ha af le _ hz zf) (one _ zy zf)).trans
    rw [show c+c+c = 3*c by ring]
    exact mul_le_mul' (by norm_num) le_rfl

end
end VFTEmulators
