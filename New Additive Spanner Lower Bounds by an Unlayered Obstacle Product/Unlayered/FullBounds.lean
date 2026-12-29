import Unlayered.Routes
import Unlayered.MeshGap
import Unlayered.PairwiseGap

namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config)

theorem length_bounds (a : C.Demand) (hz : C.m+1 ≤ len C.hi (C.label a)) :
    C.ow*C.iw ≤ 4*(C.ro*C.ri)*(C.path a).length ∧
    C.ro*C.ri*(C.path a).length ≤ 8*(C.ow*C.iw) := by
  obtain ⟨_,_,_,_,_,_,ho,ho',_⟩ := spec C.ho a
  obtain ⟨_,_,_,_,_,_,hi,hi',_⟩ := spec C.hi (C.label a)
  have hlo : C.ow ≤ 2*len C.ho a*C.ro := by exact_mod_cast ho
  have hli : C.iw ≤ 2*len C.hi (C.label a)*C.ri := by exact_mod_cast hi
  have huo : len C.ho a*C.ro ≤ 2*C.ow := by exact_mod_cast ho'
  have hui : len C.hi (C.label a)*C.ri ≤ 2*C.iw := by exact_mod_cast hi'
  rw [(C.path_spec a).1,reference]
  constructor
  · exact (Nat.mul_le_mul hlo hli).trans (by
      rw [mul_add,mul_add]
      exact le_add_right (by apply le_of_eq; ring))
  · calc
      _ ≤ C.ro*C.ri*(len C.ho a*(len C.hi (C.label a)+len C.hi (C.label a))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hz _))
      _ = 2*(len C.ho a*C.ro*(len C.hi (C.label a)*C.ri)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul huo hui)).trans_eq (by ring)

theorem sparse (hm : 0 < C.m) (hr : 0 < C.ro) (hi : 0 < C.ri)
    (hz : ∀ a : C.Demand, C.m+1 ≤ len C.hi (C.label a)) :
    (edges C.product).card ≤ 8*Fintype.card C.Node*C.inner.card := by
  have hh := sum_le_sum (s := univ) (fun a _ => (C.length_bounds a (hz a)).2)
  rw [← Finset.mul_sum _ _ (C.ro*C.ri),← C.total_edges hm,sum_const,card_univ,smul_eq_mul,
    Grid.count C.ho,C.plug_count] at hh
  have h₁ : C.ro/2*(C.oh/2)*(C.ri/2*(C.ih/2)*C.inner.card) ≤
      C.ro*C.oh*(C.ri*C.ih*C.inner.card) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.div_le_self ..) (Nat.div_le_self ..))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.div_le_self ..) (Nat.div_le_self ..)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hr hi)
  refine hh.trans ((Nat.mul_le_mul_right _ h₁).trans ?_)
  rw [C.size]
  have h₂ : C.ow*C.oh*(C.iw*C.ih) ≤ C.ow*C.oh*(C.iw*C.ih)+C.ow*C.oh*C.outer.card*C.m :=
    Nat.le_add_right ..
  exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_left (C.ro*C.ri)
    (Nat.mul_le_mul_right C.inner.card (Nat.mul_le_mul_left 8 h₂)))

structure Properties : Prop where
  vertices : C.ow*C.oh*(C.iw*C.ih) ≤ Fintype.card C.Node ∧
    Fintype.card C.Node ≤ 2*(C.ow*C.oh*(C.iw*C.ih))
  pairs : C.demands.card = C.ro/2*(C.oh/2)*C.outer.card
  density : Fintype.card C.Node*C.inner.card ≤ 128*(edges C.product).card ∧
    (edges C.product).card ≤ 8*Fintype.card C.Node*C.inner.card
  lengths : ∀ a : C.Demand, C.ow*C.iw ≤ 4*(C.ro*C.ri)*(C.path a).length ∧
    C.ro*C.ri*(C.path a).length ≤ 8*(C.ow*C.iw)
  paths : ∀ a : C.Demand, (C.path a).IsPath
  geodesic : ∀ a : C.Demand, ∀ q : C.product.Walk (C.pair a).1 (C.pair a).2,
    (C.path a).length ≤ q.length
  partition : edges C.product = univ.biUnion (fun a => (C.path a).edges.toFinset)
  disjoint : ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint
    (fun a => (C.path a).edges.toFinset)
  total : (edges C.product).card = ∑ a : C.Demand, (C.path a).length

theorem properties {gap : ℕ} (hm : 0 < C.m) (hv : C.outer.card*C.m ≤ C.iw*C.ih)
    (hr : 0 < C.ro) (hi : 0 < C.ri)
    (er : 2 ∣ C.ro) (eh : 2 ∣ C.oh) (ei : 2 ∣ C.ri) (ej : 2 ∣ C.ih)
    (hz : ∀ a : C.Demand, C.m+1 ≤ len C.hi (C.label a))
    (prices : ∀ a : C.Demand, C.Prices a gap) : C.Properties where
  vertices := C.size_bounds hv
  pairs := C.count
  density := ⟨(C.density hv hr hi er eh ei ej).trans (Nat.mul_le_mul_left 128 C.mass_le),
    C.sparse hm hr hi hz⟩
  lengths a := C.length_bounds a (hz a)
  paths a := C.simple (prices a)
  geodesic a := C.shortest (prices a)
  partition := by simp_rw [fun a => (C.path_spec a).2]; exact C.partition
  disjoint := by simp_rw [fun a => (C.path_spec a).2]; exact C.disjoint_routes hm
  total := C.total_edges hm
end
end Unlayered.Product.Config

namespace Unlayered.Pairwise
open Grid
theorem Param.short_extension (P : Param) (a : P.Idx) : P.m+1 ≤ len P.hi a := by
  have hh : P.L ≤ len P.hi a := by exact_mod_cast (P.amount a).1
  have ht : 16*P.m ≤ P.L := Nat.mul_le_mul_right _ P.large
  have := P.mp
  omega

theorem Param.properties (P : Param) {n : ℕ} (hn : 4*P.A ≤ n) (he : 2 ∣ n) :
    (P.config hn).Properties :=
  (P.config hn).properties P.mp (P.volume hn) P.ap P.rp P.even_A he P.re P.he
    (fun a => P.short_extension ((P.config hn).label a)) (fun a => (P.separation hn a).prices)

theorem Mesh.properties {P : Param} (M : Mesh P) {n : ℕ} (hn : 4*M.A ≤ n) (he : 2 ∣ n) :
    (M.config hn).Properties :=
  (M.config hn).properties P.mp (M.volume hn) M.ap P.rp M.even_A he P.re P.he
    (fun a => P.short_extension ((M.config hn).label a)) (fun a => (M.separation hn a).prices)

end Unlayered.Pairwise
