import RandomWeight
namespace Better.Noise
open Ties Finset Balls
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {n m : ℕ}
    {δ : ℝ} {U g : Sym2 V → ℝ}

structure Good (δ : ℝ) (U : Sym2 V → ℝ) : Prop where
  pos : 0 < δ
  tiny : δ*Fintype.card V < 1
  box : ∀ e, 0 < U e ∧ U e < 1
  generic : Separates U

def Optimal (g : Sym2 V → ℝ) (w : Walk (arcs G) x y n) :=
  ∀ ⦃m : ℕ⦄ (v : Walk (arcs G) x y m), energy g w ≤ energy g v

theorem fixed_min (g : Sym2 V → ℝ) (w : Walk (arcs G) x y n) :
    ∃ u : Walk (arcs G) x y n, ∀ v : Walk (arcs G) x y n, energy g u ≤ energy g v := by
  classical
  have f : (Set.range (fun v : Walk (arcs G) x y n => energy g v)).Finite := by
    apply (Set.finite_range (fun u : Fin n → Sym2 V => charge u g)).subset
    rintro _ ⟨v,rfl⟩
    exact ⟨word v,(energy_eq g v).symm⟩
  obtain ⟨r,hr,lo⟩ := exists_min_image f.toFinset id ⟨_,f.mem_toFinset.mpr ⟨w,rfl⟩⟩
  obtain ⟨u,rfl⟩ := f.mem_toFinset.mp hr
  exact ⟨u,fun v => lo _ (f.mem_toFinset.mpr ⟨v,rfl⟩)⟩

theorem beats_longer (h : Good δ U) (w : Walk (arcs G) x y n) (hshort : Short (arcs G) x y n)
    (v : Walk (arcs G) x y m) (lt : n < m) : energy (weight δ U) w < energy (weight δ U) v := by
  have bd : energy U w ≤ (n:ℝ) := by
    apply le_trans (sum_le_sum (s := range n) (fun i _ =>
      (h.box s(w.atV i,w.atV (i+1))).2.le))
    simp
  have nonneg : 0 ≤ energy U v :=
    sum_nonneg fun _ _ => (h.box _).1.le
  have card : (n:ℝ) ≤ Fintype.card V := by
    have inj : Function.Injective (fun i : Fin n => w.atV i.val) := fun i j e =>
      Fin.ext (w.inj (Subset.refl _) hshort i.isLt.le j.isLt.le e)
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at le
    exact_mod_cast le
  have jump : (n:ℝ)+1 ≤ m := by exact_mod_cast lt
  rw [expand,expand]
  linarith only [jump,mul_nonneg h.pos.le nonneg,
    (mul_le_mul_of_nonneg_left (bd.trans card) h.pos.le).trans_lt h.tiny]

theorem optimum (h : Good δ U) (r : G.Reachable x y) :
    ∃ n, ∃ w : Walk (arcs G) x y n, Short (arcs G) x y n ∧ Optimal (weight δ U) w := by
  obtain ⟨n,w,sh,_⟩ := choose_best le_rfl r
  obtain ⟨u,hu⟩ := fixed_min (weight δ U) w
  refine ⟨n,u,sh,?_⟩
  intro m v
  rcases (sh v).eq_or_lt with e|lt
  · subst m;exact hu v
  exact (beats_longer h u sh v lt).le

theorem Optimal.short {w : Walk (arcs G) x y n} (opt : Optimal (weight δ U) w)
    (h : Good δ U) : Short (arcs G) x y n := by
  have r := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n)
      (walk_bound (H := G) (fun _ _ e => mem_arcs.mp e) w))
  obtain ⟨l,v,sh,_⟩ := optimum h r
  have le : n ≤ l := le_of_not_gt (fun lt => (beats_longer h v sh w lt).not_ge (opt v))
  exact fun _ q => le.trans (sh q)

theorem Optimal.unique {w : Walk (arcs G) x y n} {v : Walk (arcs G) x y m}
    (p : Optimal (weight δ U) w) (q : Optimal (weight δ U) v) (h : Good δ U) :
    n = m ∧ ∀ i ≤ n, w.atV i = v.atV i := by
  have a := p.short h
  have b := q.short h
  have eq := le_antisymm (a v) (b w)
  subst m
  have same := le_antisymm (p v) (q w)
  rw [expand,expand,add_right_inj,mul_right_inj' h.pos.ne',energy_eq,energy_eq] at same
  have toll_eq := visible w v (h.generic _ _ _ same)
  have s : ∑ i ∈ code w, (2:ℕ)^i = ∑ i ∈ code v, (2:ℕ)^i := by
    rw [code_sum w a,code_sum v b]
    have a := mark_total w
    have b := mark_total v
    omega
  refine ⟨rfl,?_⟩
  intro i hi
  have incl := binary_sub s (show label (w.atV i) ∈ code w from
    mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  obtain ⟨j,hj,a⟩ := mem_image.mp incl
  have e : v.atV j = w.atV i := label_inj a
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  have t := v.prefixShort (Subset.refl _) b le
  rw [e] at t
  have u := w.prefixShort (Subset.refl _) (p.short h) hi
  rw [← e] at u
  have eq := le_antisymm (t (w.pre i hi)) (u (v.pre j le))
  exact e.symm.trans (congrArg v.atV eq)

end Better.Noise
