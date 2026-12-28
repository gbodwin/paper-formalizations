import RestorableShortestPaths.UnsignedPaths
import RestorableShortestPaths.CoreSize

/-! A symmetric secondary tiebreaker for Appendix B. Relabeling each
undirected edge by an artificial arc with source none makes the signed
ternary digit machinery count ordinary unordered edges. The artificial
arc list is only an incidence representation; the chosen paths are
walks of the original graph. -/
namespace RestorableShortestPaths.SymmetricWeights

universe u
variable {V : Type u} {G : Graph V} {s t : V} {p q E : Route V}

def tag (a : Arc V) : Arc (Option (Sym2 V)) := (none,some (undirected a))

theorem tag_swap (a : Arc V) : tag a.swap=tag a := by
  simp [tag,undirected,Sym2.eq_swap]

theorem tag_no_back (a : Arc V) (p : Route V) : (tag a).swap ∉ p.map tag := by
  rintro h
  obtain ⟨b,_,he⟩ := List.mem_map.mp h
  have h' := congrArg Prod.fst he
  simp [tag] at h'

theorem tag_nodup (hw : Walk G s t p) (hp : Simple t p) : (p.map tag).Nodup := by
  induction hw with
  | nil => simp
  | @cons s x t p ha hw ih =>
    obtain ⟨hn,hs⟩ := simple_cons.mp hp
    refine List.nodup_cons.mpr ⟨?_,ih hs⟩
    intro hh
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hh
    have he' : undirected b=undirected (s,x) := Option.some.inj (congrArg Prod.snd he)
    rcases undirected_eq.mp he' with h|h
    · have hh' : s=b.1 := congrArg Prod.fst h
      exact hn (hh' ▸ mem_source hb _)
    · have hh' : s=b.2 := congrArg Prod.fst h
      exact hn (hh' ▸ hw.mem_target hb)

variable [DecidableEq V]

def tie (E : Route V) (a : Arc V) : ℤ := Ternary.delta (E.map tag) (tag a)
def scale (E : Route V) : ℤ := Ternary.scale (E.map tag)

theorem tag_cost (E p : Route V) : cost (tie E) p = Ternary.bias (E.map tag) (p.map tag) := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa [Ternary.bias,tie] using congrArg (tie E a + ·) ih

theorem bound (E : Route V) (hw : Walk G s t p) (hp : Simple t p) :
    -scale E < 2*cost (tie E) p ∧ 2*cost (tie E) p < scale E := by
  rw [tag_cost]
  exact Ternary.bias_bound _ (Ternary.bounded (tag_nodup hw hp))

theorem separate (hE : Covers G E) (hp : Simple t p) (hq : Simple t q)
    (hw : Walk G s t p) (hw' : Walk G s t q) (heq : cost (tie E) p=cost (tie E) q) : p=q := by
  rw [tag_cost,tag_cost] at heq
  have hd := Ternary.digits_eq (Ternary.bounded (tag_nodup hw hp))
    (Ternary.bounded (tag_nodup hw' hq)) heq
  apply hp.eq_of_edgeFamily_subset hq hw hw'
  rintro e ⟨a,ha,rfl⟩
  obtain ⟨z,hz,hs⟩ := hE (hw.mem_adj ha)
  have ht : tag a=tag z := by
    rcases hs with h|h
    · exact congrArg tag h
    · exact (congrArg tag h).trans (tag_swap z)
  have hh := hd (tag z) (List.mem_map_of_mem hz)
  rw [←ht,Ternary.digit_eq,Ternary.digit_eq,Ternary.count _ (tag_nodup hw hp),
    Ternary.count _ (tag_nodup hw' hq),Ternary.count _ (tag_nodup hw hp),
    Ternary.count _ (tag_nodup hw' hq)] at hh
  have hm : tag a ∈ q.map tag := by
    by_contra hn
    simp [tag_no_back,hn,List.mem_map_of_mem (f:=tag) ha] at hh
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp hm
  exact ⟨b,hb,Option.some.inj (congrArg Prod.snd eq)⟩

def coarse (M : ℤ) (priority : Arc V → ℤ) (p : Route V) : ℤ :=
  (M+1)*p.length+cost priority p

def weights (M : ℤ) (priority : Arc V → ℤ) (E : Route V) (a : Arc V) : ℤ :=
  scale E*((M+1)+priority a)+tie E a

theorem weight_cost (M : ℤ) (k : Arc V → ℤ) (E p : Route V) :
    cost (weights M k E) p=scale E*coarse M k p+cost (tie E) p := by
  induction p with
  | nil => simp [coarse]
  | cons a p ih =>
    simp only [coarse,cost_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih,weights]
    ring

theorem coarse_lt (hw : Walk G s t p) (hw' : Walk G s t q)
    (hs : Simple t p) (hs' : Simple t q) {M : ℤ} {k : Arc V → ℤ}
    (h : coarse M k p < coarse M k q) :
    cost (weights M k E) p < cost (weights M k E) q := by
  have b := (bound E hw hs).2
  have b' := (bound E hw' hs').1
  have hscale : 0 < scale E := Ternary.scale_pos _
  have hmul := mul_le_mul_of_nonneg_left (show coarse M k p+1 ≤ coarse M k q by omega) hscale.le
  rw [mul_add,mul_one] at hmul
  rw [weight_cost,weight_cost]
  omega

omit [DecidableEq V] in
theorem reverse_cost {k : Arc V → ℤ} (sym : ∀ a, k a.swap=k a) (p : Route V) :
    cost k (rev p)=cost k p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [rev_cons,cost_append,cost_single,cost_cons,ih,sym,add_comm]

theorem family (G : Graph V) (E : Route V) (covers : Covers G E) (M : ℤ) (hM : 0 ≤ M)
    (k : Arc V → ℤ) (hh : ∀ a, 0 ≤ k a) (sym : ∀ a, k a.swap=k a)
    (cap : ∀ {x y p}, Walk G x y p → Simple y p → cost k p ≤ M) (f : ℕ) :
    ∃ ρ, Generates G f (weights M k E) ρ ∧ RPTS G f ρ ∧ Stable G f ρ ∧
      FamilyConsistent G f ρ ∧ ∀ F, Valid G F → F.length ≤ f → Symmetric (G.without F) (ρ F) := by
  have pos : ∀ a, 0 < weights M k E a := by
    intro a
    have hsc : 0 < scale E := Ternary.scale_pos _
    have b := Ternary.bias_bound (E.map tag) (Ternary.bounded (p := [tag a]) (by simp))
    simp only [Ternary.bias,cost_single] at b
    change -scale E < 2*tie E a ∧ _ at b
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ M+1+k a by have := hh a; omega) hsc.le
    rw [mul_one] at hm
    unfold weights
    omega
  have nonneg (p : Route V) : 0 ≤ cost k p := by
    induction p with
    | nil => rfl
    | cons a p ih => exact add_nonneg (hh a) ih
  have ex (F : Route V) (x y : V) (hr : Reach (G.without F) x y) :
      ∃ p, Opt (G.without F) (weights M k E) x y p := by
    apply exists_opt (fun {x y} _ => pos (x,y)) _ _ hr
    · intro s t p q hw hw' hp hq hlen
      apply coarse_lt hw hw' hp hq
      unfold coarse
      have hlen' : (p.length:ℤ)+1 ≤ q.length := by exact_mod_cast hlen
      have hmul := mul_le_mul_of_nonneg_left hlen' (show 0 ≤ M+1 by omega)
      rw [mul_add,mul_one] at hmul
      have := cap (hw.mono (G.without_sub F)) hp
      have := nonneg q
      omega
    · intro s t p q hw hw' hp hq hlen he
      have h1 : ¬coarse M k p < coarse M k q := fun h => (coarse_lt hw hw' hp hq h).ne he
      have h2 : ¬coarse M k q < coarse M k p := fun h => (coarse_lt hw' hw hq hp h).ne he.symm
      have hc : coarse M k p=coarse M k q := by omega
      rw [weight_cost,weight_cost,hc] at he
      exact separate (covers.without F) hp hq hw hw' (add_left_cancel he)
  classical
  let ρ : Family V := fun F x y => if hr : Reach (G.without F) x y then (ex F x y hr).choose else []
  have hg : Generates G f (weights M k E) ρ := by
    intro F _ _
    exact ⟨fun {x y} hr => by simpa [ρ,hr] using (ex F x y hr).choose_spec,fun hr => by simp [ρ,hr]⟩
  refine ⟨ρ,hg,hg.rpts,hg.stable,hg.consistent,?_⟩
  intro F hv hf s t hst
  have hs := (hg F hv hf).hit hst
  have ht := (hg F hv hf).hit (show Reach (G.without F) t s from
    hs.shortest.walk.reverse.reach)
  have sw (a : Arc V) : weights M k E a.swap=weights M k E a := by simp [weights,tie,sym,tag_swap]
  apply Eq.symm
  apply hs.unique _ ht.shortest.walk.reverse
  rw [reverse_cost sw]
  exact (ht.min _ hs.shortest.walk.reverse).trans_eq (reverse_cost sw _)

end RestorableShortestPaths.SymmetricWeights
