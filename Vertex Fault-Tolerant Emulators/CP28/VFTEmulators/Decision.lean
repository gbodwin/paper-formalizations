import VFTEmulators.Feasible
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Graph V} {x y u v : V}
    {W : Sym2 V → ℝ≥0∞} {F : Finset V} {k f d m n : ℕ}
    {p : V × V} {s : Ledger V} {c : ℝ≥0∞}

omit [Fintype V] [DecidableEq V] in
theorem hop_lower (G H : Graph V) (F : Finset V) (x y : V) :
    dist H unitW F x y ≤ cost G H unitW F x y := by
  apply le_dist
  intro a p
  induction p with
  | nil h => simp [self _ _ h]
  | @cons x y z b hx e q ih =>
    have le : unitW x y ≤ dist G unitW F x y := by
      apply le_dist
      intro a r
      cases r with
      | nil => exact (e.1 rfl).elim
      | cons => exact le_self_add
    exact (tri _ _ _ x y z).trans (add_le_add ((edge _ hx q.start e).trans le) ih)

omit [DecidableEq V] [Fintype V] in
theorem path_price (sub : H ⊆ G) (light : ∀ a ∈ H, W a ≤ c)
    (le : dist H unitW F x y ≤ m) :
    x ∉ F ∧ y ∉ F ∧ cost G H (undirected W) F x y ≤ (m : ℝ≥0∞)*c := by
  obtain ⟨j,eq,path⟩ := attained (fun _ _ _ => unit_nat) (le.trans_lt (ENNReal.natCast_lt_top _))
  refine ⟨path.start,path.stop,?_⟩
  suffices aux : ∀ {x y a}, Route H unitW F x y a →
      cost G H (undirected W) F x y ≤ a*c from
    (aux path).trans (mul_le_mul' (eq.ge.trans le) le_rfl)
  intro x y a r
  induction r with
  | nil h => simp [cost,self _ _ h]
  | @cons u v z b hu e q ih =>
    rw [add_mul,unitW,one_mul]
    have a := edge (undirected W) hu q.start (e.mono sub)
    exact (tri H _ F u v z).trans (add_le_add
      ((edge _ hu q.start e).trans (a.trans (light _ e.2))) ih)

theorem useful_arms (sub : H ⊆ G) (light : ∀ a ∈ H, W a ≤ W s(x,y))
    (g : Adj G x y) (hx : x ∉ F) (hy : y ∉ F)
    (far : (↑(2*k-1 : ℕ) : ℝ≥0∞)*W s(x,y) < cost G H (undirected W) F x y) :
    feasible H F x y k ⊆ useful G H (undirected W) (2*k-1) F x y := by
  intro p hp
  obtain ⟨_,b,m,n,lt,a,r⟩ := feasible_iff.mp hp
  obtain ⟨hu,_,l⟩ := path_price sub light a
  obtain ⟨hv,_,q⟩ := path_price sub light r
  rw [cost_swap] at q
  have len : 2*(m+n)+1 ≤ 2*k-1 := by omega
  cases b with
  | true => exact one_shortcut hu hv (edge _ hx hy g) far l q rfl len
  | false =>
    rw [useful_reverse]
    rw [cost_swap] at far
    have eq : W s(y,x) = W s(x,y) := congrArg W Sym2.eq_swap
    exact one_shortcut hu hv ((edge _ hy hx g.rev).trans_eq eq) far l q eq len

theorem skip_resolved (hk : 0 < k) (sub : s.1.toFinset ⊆ G)
    (light : ∀ a ∈ s.1.toFinset, W a ≤ W s(x,y)) (g : Adj G x y)
    (fresh : s(x,y) ∉ s.1.toFinset)
    (high : 4*k*f*d^(k-1) ≤ value s.1.toFinset x y k (d^(k-1)) s.2) :
    resolved G (undirected W) f (2*k-1) (f*d^(k-1)) s s(x,y) := by
  have aux : ∀ F : Finset V, F.card ≤ f → x ∉ F → y ∉ F →
      cost G s.1.toFinset (undirected W) F x y ≤ (↑(2*k-1 : ℕ) : ℝ≥0∞)*W s(x,y) ∨
      f*d^(k-1) ≤ mass G s.1.toFinset (undirected W) s.2 (2*k-1) F x y := by
    intro F h hx hy
    by_cases ok : dist s.1.toFinset unitW F x y ≤ ↑(2*k-1 : ℕ)
    · exact .inl (path_price sub light ok).2.2
    apply or_iff_not_imp_left.mpr
    intro fail
    exact (skip_case hk g.1 fresh high h hx hy (lt_of_not_ge ok)).trans
      (sum_le_sum_of_subset (useful_arms sub light g hx hy (lt_of_not_ge fail)))
  intro F h a b eq ha hb _
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact aux F h ha hb
  unfold mass undirected
  change cost G s.1.toFinset (undirected W) F a b ≤ _ ∨
    _ ≤ ∑ p ∈ useful G s.1.toFinset (undirected W) (2*k-1) F a b, s.2 p
  rw [cost_swap,useful_reverse,show W s(a,b) = W s(b,a) from congrArg W Sym2.eq_swap]
  exact aux F h hb ha

end
end VFTEmulators.Dual
