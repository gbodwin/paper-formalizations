import RestorableShortestPaths.CutRounds
import RestorableShortestPaths.CoreReal
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

/-! A fixed finite graph encoding an unrestricted precision comparison. The
cut separates {0,1,5} from {2,3,4}; its two crossing edge weights are fixed.
Only 0--1 depends on the left input and only 3--4 on the right input. -/
namespace RestorableShortestPaths.Precision.SixCycle

abbrev V := Fin 6
def nb (v : V) : List V := [v+1,v-1]
def G : Graph V where
  adj u v := v ∈ nb u
  symm := by decide +kernel
  loopless := by decide +kernel

instance (a b : V) : Decidable (G.adj a b) := inferInstanceAs (Decidable (b ∈ nb a))

def leftSide (v : V) : Bool := v=0 || v=1 || v=5

def upper (a : Arc V) : Bool := decide (a=(0,1) ∨ a=(1,0))
def lower (a : Arc V) : Bool := decide (a=(3,4) ∨ a=(4,3))

def weights (x y : ℕ) (a : Arc V) : ℚ :=
  1+(if upper a then perturb x else 0)+(if lower a then perturb y else 0)

theorem cut_static (x y : ℕ) (a b : V) (h : leftSide a ≠ leftSide b) :
    weights x y (a,b)=1 := by
  have z : ∀ a b : V, leftSide a ≠ leftSide b → upper (a,b)=false ∧ lower (a,b)=false := by
    decide +kernel
  simp [weights,(z a b h).1,(z a b h).2]

theorem private_inputs :
    (∀ a b : V, upper (a,b)=true → leftSide a=true ∧ leftSide b=true) ∧
    (∀ a b : V, lower (a,b)=true → leftSide a=false ∧ leftSide b=false) := by decide +kernel

def grow (s : V) : ℕ → List (V × Route V)
  | 0 => [(s,[])]
  | k+1 => (nb s).flatMap fun v => (grow v k).map fun h => (h.1,(s,v)::h.2)

theorem grow_complete {s t : V} {p : Route V} (h : Walk G s t p) :
    (t,p) ∈ grow s p.length := by
  induction h with
  | nil => simp [grow]
  | cons h _ ih =>
    apply List.mem_flatMap.mpr
    exact ⟨_,h,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

def upCount (p : Route V) := p.countP upper
def loCount (p : Route V) := p.countP lower

theorem cost_formula (x y : ℕ) (p : Route V) :
    cost (weights x y) p = (p.length:ℚ)+upCount p*perturb x+loCount p*perturb y := by
  induction p with
  | nil => simp [upCount,loCount]
  | cons a p ih =>
    simp only [cost_cons,weights,ih,List.length_cons,upCount,loCount,List.countP_cons]
    cases upper a <;> cases lower a <;> simp <;> ring

def pathA : Route V := [(0,1),(1,2),(2,3)]
def pathB : Route V := [(0,5),(5,4),(4,3)]

theorem candidate_walks : Walk G 0 3 pathA ∧ Walk G 0 3 pathB := by
  constructor <;> exact .cons (by decide) (.cons (by decide) (.cons (by decide) (.nil _)))

private theorem exhaustive : ∀ s : V, ∀ k : Fin 6,
    ∀ a ∈ grow s k.val, ∀ b ∈ grow s k.val,
      a.1=b.1 → (vertices a.1 a.2).Nodup → (vertices b.1 b.2).Nodup → a.2≠b.2 →
      (upCount a.2=1 ∧ loCount a.2=0 ∧ upCount b.2=0 ∧ loCount b.2=1) ∨
      (upCount a.2=0 ∧ loCount a.2=1 ∧ upCount b.2=1 ∧ loCount b.2=0) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 10000000 in
  decide +kernel

theorem simple_length {t : V} {p : Route V} (hp : Simple t p) : p.length<6 := by
  have h := List.Nodup.length_le_card hp
  simp [vertices] at h
  omega

theorem distinguish {x y : ℕ} (hne : x≠y) {s t : V} {p q : Route V}
    (hw : Walk G s t p) (hw' : Walk G s t q) (hp : Simple t p) (hq : Simple t q)
    (len : p.length=q.length) (he : cost (weights x y) p=cost (weights x y) q) : p=q := by
  by_contra hn
  have inq : (t,q) ∈ grow s p.length := len ▸ grow_complete hw'
  have split := exhaustive s ⟨p.length,simple_length hp⟩ _ (grow_complete hw) _ inq rfl hp hq hn
  rw [cost_formula,cost_formula,len] at he
  rcases split with ⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;> simp [a,b,c,d] at he
  · exact hne (perturb_strict.injective he)
  · exact hne (perturb_strict.injective he.symm)

theorem perturb_bounds (k : ℕ) : 0 ≤ perturb k ∧ perturb k < 1/16 := by
  have hpos : (0:ℚ)<(k:ℚ)+1 := by positivity
  have hge : (1:ℚ) ≤ (k:ℚ)+1 := by linarith [Nat.cast_nonneg (α := ℚ) k]
  have hlow := one_div_pos.mpr hpos
  have hhi := one_div_le_one_div_of_le (by decide : (0:ℚ)<1) hge
  unfold perturb
  constructor <;> linarith

theorem weight_bounds (x y : ℕ) (a : Arc V) :
    1 ≤ weights x y a ∧ weights x y a < 1+1/8 := by
  obtain ⟨hx,hx'⟩ := perturb_bounds x
  obtain ⟨hy,hy'⟩ := perturb_bounds y
  unfold weights
  cases upper a <;> cases lower a <;> simp <;> constructor <;> linarith

theorem route_bounds (x y : ℕ) (p : Route V) :
    (p.length:ℚ) ≤ cost (weights x y) p ∧ cost (weights x y) p ≤ p.length*(1+1/8:ℚ) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨ha,hb⟩ := weight_bounds x y a
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,cost_cons]
    constructor <;> linarith [ih.1,ih.2]

theorem shorter {t : V} {p q : Route V} (x y : ℕ) (hs : Simple t p)
    (h : p.length<q.length) : cost (weights x y) p < cost (weights x y) q := by
  have hl : (p.length:ℚ) ≤ 5 := by exact_mod_cast (show p.length ≤ 5 by have := simple_length hs; omega)
  have hq : (p.length:ℚ)+1 ≤ q.length := by exact_mod_cast h
  linarith [(route_bounds x y p).2,(route_bounds x y q).1]

theorem admissible {x y : ℕ} (hne : x≠y) {s t : V} (hr : Reach G s t) :
    ∃ p, Opt G (weights x y) s t p := by
  classical
  obtain ⟨u,hu⟩ := hr.shortest
  let cand := (grow s u.length).toFinset.filter (fun z => z.1=t ∧ Shortest G s t z.2)
  have put {q : Route V} (hq : Shortest G s t q) : (t,q) ∈ cand := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,rfl,hq⟩
    simpa only [Nat.le_antisymm (hq.min _ hu.walk) (hu.min _ hq.walk)] using grow_complete hq.walk
  obtain ⟨⟨z,p⟩,hmem,hmin⟩ := cand.exists_min_image (fun z => cost (weights x y) z.2) ⟨_,put hu⟩
  obtain ⟨rfl,hp⟩ := (Finset.mem_filter.mp hmem).2
  have least (q : Route V) (hw : Walk G s z q) : cost (weights x y) p ≤ cost (weights x y) q := by
    rcases (hp.min _ hw).lt_or_eq with hl|hl
    · exact (shorter x y hp.simple hl).le
    · exact hmin (z,q) (put ⟨hw,fun r hr => hl ▸ hp.min r hr⟩)
  refine ⟨p,hp,least,?_⟩
  intro q hw hle
  have hl : q.length=p.length := le_antisymm (by
    by_contra! h
    exact (not_lt_of_ge hle) (shorter x y hp.simple h)) (hp.min _ hw)
  have hq : Shortest G s z q := ⟨hw,fun r hr => hl ▸ hp.min r hr⟩
  exact distinguish hne hw hp.walk hq.simple hp.simple hl (le_antisymm hle (least q hw))

private theorem between : ∀ k : Fin 4, ∀ c ∈ grow 0 k.val,
    c.1=3 → c.2=pathA ∨ c.2=pathB := by decide +kernel

theorem branch_choice {x y : ℕ} (hne : x≠y) {p : Route V} (hp : Opt G (weights x y) 0 3 p) :
    (p=pathA ↔ x<y) ∧ (p=pathB ↔ y<x) := by
  have hl : p.length ≤ 3 := hp.shortest.min _ candidate_walks.1
  have alt := between ⟨p.length,by omega⟩ _ (grow_complete hp.shortest.walk) rfl
  have hA : cost (weights x y) pathA = 3+perturb x := by
    rw [cost_formula]
    norm_num [upCount,loCount,pathA,upper,lower]
  have hB : cost (weights x y) pathB = 3+perturb y := by
    rw [cost_formula]
    norm_num [upCount,loCount,pathB,upper,lower]
  have hdiff : pathA ≠ pathB := by decide
  rcases alt with rfl|rfl
  · have h := hp.min _ candidate_walks.2
    rw [hA,hB] at h
    have hxy : x<y := lt_of_le_of_ne (perturb_strict.le_iff_le.mp (by linarith)) hne
    simp [hxy,hdiff,not_lt_of_gt hxy]
  · have h := hp.min _ candidate_walks.1
    rw [hA,hB] at h
    have hyx : y<x := lt_of_le_of_ne (perturb_strict.le_iff_le.mp (by linarith)) hne.symm
    simp [hyx,Ne.symm hdiff,not_lt_of_gt hyx]

/-- With local initial weights, no deterministic synchronous finite-message
cut can always output the selected predecessor at vertex 3. The bit tested
is "my parent is 2". Both incident edges of vertex 3 are on Bob's side or
fixed. The run has arbitrary states, arbitrary local computation, and any
fixed finite round and packet bounds. -/
theorem no_bounded_spt {L R : Type*} (m : CutMachine L R) (A B rounds : ℕ)
    (ha : ∀ l, m.sendL l ≤ A) (hb : ∀ r, m.sendR r ≤ B) (l : ℕ → L) (r : ℕ → R) :
    ¬∀ x y, x≠y → ∃ p, Opt G (weights x y) 0 3 p ∧
      (m.run rounds (l x) (r y)=true ↔ (2,3) ∈ p) := by
  intro h
  apply no_bounded_round_comparison m A B rounds ha hb l r
  intro x y hne
  obtain ⟨p,hp,hh⟩ := h x y hne
  have hb := branch_choice hne hp
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · have eq := hb.1.mpr hxy
    simpa [hxy] using hh.mpr (eq ▸ (by decide : (2,3) ∈ pathA))
  · have eq := hb.2.mpr hyx
    have hfalse : m.run rounds (l x) (r y) ≠ true := fun ha => (by decide : (2,3) ∉ pathB) (eq ▸ hh.mp ha)
    simpa [not_lt_of_gt hyx] using Bool.eq_false_iff.mpr hfalse

end RestorableShortestPaths.Precision.SixCycle
