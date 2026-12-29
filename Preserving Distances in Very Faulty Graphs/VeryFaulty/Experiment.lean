import VeryFaulty.Chance
import VeryFaulty.BFS

namespace VeryFaulty.Source
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {R : Rel V} {t : V} {S T : Finset V} {k f L D : ℕ}

noncomputable def suffixes (R : Rel V) (sym : Bool) (t : V) (T : Finset V) (z : Scenario V f) :=
  candidates (alive R sym (readFaults z))
    (alive (prune R t T (Near R t 1 T)) sym (readFaults z)) z.1 t

theorem with_sample (pl : Plan R S t T) (sym : Bool) (W : Finset V)
    (hitW : ∀ z : Scenario V (f+1), L ≤ (suffixes R sym t T z).card →
      ∃ x ∈ W, x ∈ suffixes R sym t T z) :
    ∀ J, Covers (prune R t T (Near R t 1 T)) sym (Near R t L T ∪ W) t J f →
      Covers R sym S t (Near R t 1 T ∪ J) (f+1) := by
  classical
  let E := Near R t 1 T
  let Q := prune R t T E
  let A := fun (s : V) (F : Edges V) => candidates (alive R sym F) (alive Q sym F) s t
  let U := Near R t L T ∪ W
  intro J cov s hs F hc a p
  by_cases hn : Last (alive R sym F) s t E a
  · obtain ⟨x,hx,q,e⟩ := hn
    exact ⟨x,mem_union_left _ hx,q,e⟩
  have n : (rest sym F t T E).card ≤ f := by have := charged pl hs p hn; unfold E; omega
  have st : s ∈ T := by
    obtain ⟨B,hb,sp⟩ := pl.2.2 _ hs
    exact hb (sp.2.1 a (p.1.mono (fun _ _ h => h.1)) (best_tail p).1)
  obtain ⟨x,hx,b,c,q,r,eq⟩ := divergence st pl.1 p hn
  have use : ∃ y ∈ U, Suffix (alive R sym F) (alive Q sym F) s t y a := by
    by_cases h : c+1 ≤ L
    · exact ⟨x,mem_union_left _ (mem_filter.mpr ⟨hx,_,h,r.mono (fun _ _ e => e.1.1)⟩),b,c,q,r,eq⟩
    have large : L ≤ (A s F).card := (Nat.le_of_not_ge h).trans
      (many (fun _ _ e => ⟨e.1.1,e.2⟩) p q r eq)
    obtain ⟨z,hz,hf⟩ := encode s F hc
    have hA : L ≤ (A z.1 (readFaults z)).card := by rw [hz,hf]; exact large
    obtain ⟨y,hy,hc'⟩ := hitW z hA
    change y ∈ A z.1 (readFaults z) at hc'
    rw [hz,hf] at hc'
    obtain ⟨d,hd,hu⟩ := (mem_filter.mp hc').2
    have he : d = a := by have := p.2 hd.1; have := hd.2 p.1; omega
    exact ⟨y,mem_union_right _ hy,he ▸ hu⟩
  obtain ⟨y,hy,hr⟩ := use
  obtain ⟨v,hv,m,e⟩ := recurse cov p hy hr n
  exact ⟨v,mem_union_right _ hv,m,e⟩


structure Space where
  Ω : Type
  [finite : Fintype Ω]
attribute [instance] Space.finite

def threshold (L f : ℕ) := L^(2^f)/2

def tape (V : Type) [Fintype V] (L k : ℕ) : ℕ → Space
  | 0 => ⟨Fin 1⟩
  | f+1 => ⟨Draw V (threshold L f) k × (tape V L k f).Ω⟩

omit [DecidableEq V] in
theorem tape_pos (hn : 0 < Fintype.card V) : 0 < Fintype.card (tape V L k f).Ω := by
  induction f with
  | zero => exact (show 0 < Fintype.card (Fin 1) by simp)
  | succ f ih =>
    change 0 < Fintype.card (Draw V (threshold L f) k × (tape V L k f).Ω)
    rw [Fintype.card_prod,Fintype.card_fun]; exact Nat.mul_pos (Nat.pow_pos hn) ih

def capped {m : ℕ} (z : Fin m → V) :=
  if Fintype.card V ≤ m then univ else sample z

theorem cap_sub {m : ℕ} (z : Fin m → V) : sample z ⊆ capped z := by
  unfold capped; split
  · exact subset_univ _
  · exact Subset.refl _

theorem cap_bound {m : ℕ} (z : Fin m → V) : (capped z).card ≤ m := by
  unfold capped; split
  · rwa [card_univ]
  · exact card_image_le.trans (by simp)

noncomputable def runTarget (sym : Bool) (t : V) (L k : ℕ) :
    (f : ℕ) → Rel V → Finset V → (tape V L k f).Ω → Finset V
  | 0,R,S,_ => Near R t 1 (BFS.support R S t)
  | f+1,R,S,z =>
    let T := BFS.support R S t
    let E := Near R t 1 T
    let U := Near R t (threshold L f) T ∪ capped z.1
    E ∪ runTarget sym t L k f (prune R t T E) U z.2

theorem run_correct (R : Rel V) (sym : Bool) (S : Finset V) (t : V) (f : ℕ)
    (hk : D * Fintype.card (Scenario V f) ≤ 2^k) (hk' : 0 < k)
    (hd : 0 < D) (hl : 2 ≤ L)
    (hn : L^(2^f) ≤ Fintype.card V)
    (hs : S.card * L^(2^f) ≤ 8*Fintype.card V*k) :
    Chance D f (fun z =>
      let E := runTarget sym t L k f R S z
      E.card*L*L^(2^f) + 8*Fintype.card V*k*L ≤ 16*Fintype.card V*k*L^(2^f) ∧
        Covers R sym S t E f) := by
  let n := Fintype.card V
  induction f generalizing R S with
  | zero =>
    apply Chance.sure
    intro z
    rw [runTarget]
    let T := BFS.support R S t
    have pl : Plan R S t T := BFS.correct R S t
    constructor
    · have := pl.2.1 1
      simp only [Nat.pow_zero,pow_one] at hs
      have he := (Nat.mul_le_mul_right L (show (Near R t 1 T).card ≤ S.card by omega)).trans hs
      simp only [Nat.pow_zero,pow_one]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right L he) _).trans (by apply le_of_eq; ring)
    intro s hm F hc a p
    apply unaffected pl hm p
    have he : F = ∅ := card_eq_zero.mp (by omega)
    simp [he]
  | succ f ih =>
    let T := BFS.support R S t
    have pl : Plan R S t T := BFS.correct R S t
    let x := L^(2^f)
    have hx : L ≤ x := Nat.le_self_pow (by positivity) L
    have hn' : x ≤ n := le_trans (Nat.pow_le_pow_right (by omega : 0 < L)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))) hn
    have hs' : S.card*(x*x) ≤ 8*n*k := by
      unfold x n; rwa [pow_succ, pow_mul,pow_two] at hs
    have good := sample_success (suffixes (f := f+1) R sym t T)
      (by unfold threshold; omega : 0 < threshold L f) hk hk' (Fintype.card_pos_iff.mpr ⟨t⟩)
    have hkk : D * Fintype.card (Scenario V f) ≤ 2^k := by
      apply le_trans _ hk
      simp only [Scenario,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_option]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    conv => arg 2; rw [Nat.add_comm f 1]
    change Chance D (1+f) (fun z : Draw V (threshold L f) k × (tape V L k f).Ω =>
      let E := runTarget sym t L k (f+1) R S z
      E.card*L*L^(2^(f+1)) + 8*Fintype.card V*k*L ≤ 16*Fintype.card V*k*L^(2^(f+1)) ∧
        Covers R sym S t E (f+1))
    apply Chance.bind hd good
    intro z hz
    let W := capped z
    let U := Near R t (threshold L f) T ∪ W
    have hw : W.card ≤ (n/(x/2)+1)*k := cap_bound z
    have hu := (card_union_le (Near R t (threshold L f) T) W).trans
      (Nat.add_le_add (pl.2.1 _) hw)
    apply (ih (prune R t T (Near R t 1 T)) U hkk hn'
      (next_size n S.card k x U.card (by omega) hs' hu hn')).mono
    intro w hh
    let J := runTarget sym t L k f (prune R t T (Near R t 1 T)) U w
    have hj : J.card*L*x + 8*n*k*L ≤ 16*n*k*x := hh.1
    change (Near R t 1 T ∪ J).card * L * L^(2^(f+1)) + 8*n*k*L ≤ 16*n*k*L^(2^(f+1)) ∧ Covers R sym S t (Near R t 1 T ∪ J) (f+1)
    have hit : ∀ i : Scenario V (f+1), threshold L f ≤ (suffixes R sym t T i).card →
        ∃ x ∈ W, x ∈ suffixes R sym t T i := by
      intro i hi
      obtain ⟨u,hu,h⟩ := hz i hi
      exact ⟨u,cap_sub z hu,h⟩
    refine ⟨?_,with_sample pl sym W hit J hh.2⟩
    let B := 8*n*k
    have h₁ : (Near R t 1 T).card * (x*x) ≤ B := by
      have he : (Near R t 1 T).card ≤ S.card := by simpa using pl.2.1 1
      exact (Nat.mul_le_mul_right _ he).trans hs'
    rw [pow_succ,pow_mul,pow_two]
    change J.card*L*x + B*L ≤ 16*n*k*x at hj
    change _ + B*L ≤ 16*n*k*(x*x)
    let E := Near R t 1 T
    calc
      _ ≤ (E.card+J.card)*L*(x*x) + B*L :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_union_le _ _))) _
      _ = J.card*L*x*x + (E.card*(x*x)*L+B*L) := by ring
      _ ≤ J.card*L*x*x + (B*L+B*L) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₁) _) _
      _ = J.card*L*x*x + B*L*2 := by ring
      _ ≤ J.card*L*x*x + B*L*x := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (J.card*L*x+B*L)*x := by ring
      _ ≤ _ := (Nat.mul_le_mul_right x hj).trans (by apply le_of_eq; ring)

noncomputable def pack (R : Rel V) (E : V → Finset V) : Edges V := by
  classical
  exact (univ.biUnion (fun t => (E t).image fun x => (x,t))).filter fun z => R z.1 z.2

theorem pack_spec (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (valid : Valid sym R)
    (E : V → Finset V) (cov : ∀ t, Covers R sym S t (E t) f) (b : ℕ)
    (hc : ∀ t, (E t).card ≤ b) :
    Sourcewise R sym S f (pack R E) ∧ (pack R E).card ≤ Fintype.card V * b := by
  classical
  let columns := fun t => (E t).image fun x => (x,t)
  let H := (univ.biUnion columns).filter fun z => R z.1 z.2
  refine ⟨last_edges ?_ ?_,?_⟩
  · rintro x y (he|⟨h,he⟩)
    · exact (mem_filter.mp he).2
    · exact valid h (mem_filter.mp he).2
  · intro t s hs F hf a p
    obtain ⟨x,hx,r,e⟩ := cov t hs F hf p
    have hh : (x,t) ∈ H := mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,mem_univ _,
      mem_image.mpr ⟨x,hx,rfl⟩⟩,e.1⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hh⟩,r,e⟩
  · have h := card_biUnion_le_card_mul univ columns b (fun t _ => card_image_le.trans (hc t))
    exact (card_filter_le _ _).trans (by simpa using h)


noncomputable def run (R : Rel V) (sym : Bool) (S : Finset V) (f L k : ℕ)
    (z : (tape V L k f).Ω) : Edges V := by
  classical
  exact if 2 ≤ L then pack R (fun t => runTarget sym t L k f R S z)
    else univ.filter fun e => R e.1 e.2

theorem run_scaled (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (valid : Valid sym R)
    (hl : 0 < L) (hn : L^(2^f) ≤ Fintype.card V)
    (hs : S.card*L^(2^f) ≤ 8*Fintype.card V*k)
    (hk : D * Fintype.card (Scenario V f) ≤ 2^k) (hk' : 0 < k) (hd : 0 < D) :
    Chance D (Fintype.card V*f) (fun z => let H := run R sym S f L k z
      Sourcewise R sym S f H ∧ H.card*L ≤ 16*Fintype.card V^2*k) := by
  classical
  let n := Fintype.card V
  by_cases h : 2 ≤ L
  · have hh := Chance.union hd _ (fun t => run_correct R sym S t f hk hk' hd h hn hs)
    apply hh.mono
    intro z hz
    let E := fun t => runTarget sym t L k f R S z
    have he (t) : (E t).card ≤ 16*n*k/L :=
      (Nat.le_div_iff_mul_le hl).mpr ((Nat.mul_le_mul_right_iff
        (Nat.pow_pos hl : 0 < L^(2^f))).mp ((Nat.le_add_right _ _).trans (hz t).1))
    obtain ⟨sw,hc⟩ := pack_spec R sym S f valid E (fun t => (hz t).2) _ he
    simp only [run,ite_eq_left h]
    refine ⟨sw,?_⟩
    calc
      _ ≤ n*(16*n*k/L)*L := Nat.mul_le_mul_right _ hc
      _ ≤ n*(16*n*k) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by unfold n; ring
  apply Chance.sure
  intro z
  simp only [run,ite_eq_right h]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro a b (he|⟨h',he⟩)
    · exact (mem_filter.mp he).2
    · exact valid h' (mem_filter.mp he).2
  · intro s _ F _ t d p
    exact p.1.mono fun _ _ he => ⟨.inl (mem_filter.mpr ⟨mem_univ _,he.1⟩),he.2⟩
  · have he : L = 1 := by omega
    rw [he,mul_one]
    apply (card_filter_le _ _).trans
    rw [card_univ,Fintype.card_prod,pow_two]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans (Nat.le_mul_of_pos_right _ hk')

def denom (n f c : ℕ) := (n*f+1)*n^c+1
def trials (n f c : ℕ) := logBudget n f + ((n.log2+1)*(c+1)+f+2)

theorem enough (n f c : ℕ) (hn : 0 < n) :
    denom n f c ≤ 2^((n.log2+1)*(c+1)+f+2) := by
  have a : n*f+1 ≤ n*(f+1) := by rw [Nat.mul_succ]; omega
  have b : f+1 ≤ 2^(f+1) := Nat.lt_two_pow_self.le
  let g := 2^(n.log2+1)
  have h : n ≤ g := Nat.lt_log2_self.le
  have hp : 0 < n^c := Nat.pow_pos hn
  unfold denom
  calc
    _ ≤ (n*(f+1))*n^c + n*(f+1)*n^c :=
      Nat.add_le_add (Nat.mul_le_mul_right _ a) (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    _ = 2*(n^(c+1)*(f+1)) := by rw [pow_succ]; ring
    _ ≤ 2*(g^(c+1)*2^(f+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h _) b)
    _ = _ := by unfold g; rw [← pow_mul,← pow_add, Nat.mul_comm 2,← pow_succ]; congr 1

omit [DecidableEq V] in
theorem budget_ok (c : ℕ) (hn : 0 < Fintype.card V) :
    denom (Fintype.card V) f c * Fintype.card (Scenario V f) ≤ 2^trials (Fintype.card V) f c := by
  unfold trials
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul (scenarios V f).le (enough _ f c hn)

end VeryFaulty.Source
