import PhysicalNet
namespace GreedyShortcuts.ChainDistance.Context
open Finset DirectedPaths
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)
variable {H : Finset (V × V)} {s z : V} {k g m : ℕ}

def Dense (H : Finset (V × V)) (s : V) (g m k : ℕ) : Prop :=
  ∀ u, (s,u) ∈ T.important → m ≤ T.distance H s u →
    g < (T.incoming H s u k).card * (k*k)

theorem net_descent (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hz : (s,z) ∈ T.important) (hk : 0 < k) (hd : T.Dense H s g m k)
    (q : ℕ) (hhigh : m+2*k+4*k*q^2 ≤ T.distance H s z)
    (S : ℕ → Finset V) (hS : ∀ l ≤ q^2, T.Net H s z (m+4*k*l) k (S l))
    (hn : ((range (q^2+1)).biUnion S).card < 2^q) : False := by
  classical
  let nodes := (range (q^2+1)).biUnion S
  let r := fun v => (T.distance H s v-m)/(4*k)
  let pop := fun v => (S 0).filter fun u => Reachable T.G u v
  have rank (l : ℕ) (hl : l ≤ q^2) (t : V) (ht : t ∈ S l) : r t = l := by
    have he := ((hS l hl).1 t ht).2.1
    simp only [r,he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega : 0 < 4*k)]
  have member (l : ℕ) (hl : l ≤ q^2) (t : V) (ht : t ∈ S l) : t ∈ nodes :=
    Finset.mem_biUnion.mpr ⟨l,Finset.mem_range.mpr (by omega),ht⟩
  have hPop (t : V) (ht : t ∈ nodes) : (pop t).Nonempty := by
    obtain ⟨l,hl,htl⟩ := Finset.mem_biUnion.mp ht
    have hl' := Finset.mem_range.mp hl
    obtain ⟨hi,hr,hz',_⟩ := (hS l (by omega)).1 _ htl
    cases l with
    | zero => exact ⟨t,Finset.mem_filter.mpr ⟨htl,reachable_refl _ _⟩⟩
    | succ l =>
      rw [Nat.mul_succ] at hr
      obtain ⟨u,hu,huv⟩ := (hS 0 (by omega)).2 t hi hz' (by simp only [Nat.mul_zero]; omega)
      exact ⟨u,Finset.mem_filter.mpr ⟨hu,huv⟩⟩
  have avoid : LayerAvoidance.CanAvoid nodes r pop := by
    intro t ht hr u hu
    obtain ⟨l,hl,htl⟩ := Finset.mem_biUnion.mp ht
    have hl' := Finset.mem_range.mp hl
    have hrt := rank l (by omega) t htl
    obtain ⟨hti,htr,htz,_⟩ := (hS l (by omega)).1 _ htl
    obtain ⟨hu0,_⟩ := Finset.mem_filter.mp hu
    obtain ⟨hui,hur,_,hlow⟩ := (hS 0 (by omega)).1 _ hu0
    simp only [Nat.mul_zero,Nat.add_zero] at hur hlow
    cases l with
    | zero => omega
    | succ l =>
      rw [Nat.mul_succ] at htr
      have low (y : V) (hy : y ∈ T.incoming H s u k) :
          T.distance H s y + 3*k < T.distance H s t := by
        obtain ⟨hs,hyu,_⟩ := T.mem_incoming.mp hy
        have h := hlow y hs hyu
        omega
      obtain ⟨p,hpi,hpr,hpt,hnot⟩ := T.incoming_avoidance hH hc hti k hk (by omega)
        low (hd u hui hur.ge)
      obtain ⟨w,hw,hwp⟩ := (hS l (by omega)).2 p hpi (reachable_trans hpt htz) (by omega)
      refine ⟨w,member l (by omega) w hw,by rw [rank l (by omega) w hw,hrt],?_,?_⟩
      · intro b hb
        obtain ⟨hb0,hbw⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hb0,reachable_trans hbw (reachable_trans hwp hpt)⟩
      · exact fun h => hnot (reachable_trans (Finset.mem_filter.mp h).2 hwp)
  obtain ⟨t,ht,_⟩ := (hS (q^2) le_rfl).2 z hz (reachable_refl _ _) (by omega)
  have hsub : pop t ⊆ nodes := fun u hu => member 0 (by omega) u (Finset.mem_filter.mp hu).1
  have hlt := LayerAvoidance.rank_lt_square_of_small_populations nodes r pop hPop avoid
    (member (q^2) le_rfl t ht) hn ((Finset.card_le_card hsub).trans_lt hn)
  exact hlt.ne (rank (q^2) le_rfl t ht)

/-- No small cardinality premise for the terminal scale. -/
theorem terminal_descent (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hz : (s,z) ∈ T.important) (hk : 0 < k) (hm : 0 < m) (hd : T.Dense H s g m k)
    (q : ℕ) (hn : Fintype.card V < 2^q) :
    T.distance H s z < m+2*k+4*k*q^2 := by
  classical
  by_contra! hhigh
  let S := fun l : ℕ => univ.filter fun u => (s,u) ∈ T.important ∧
    T.distance H s u = m+4*k*l ∧ Reachable T.G u z ∧
    ∀ y, Reachable T.G s y → Reachable T.G y u → T.distance H s y < m+4*k*l+k
  apply T.net_descent hH hc hz hk hd q hhigh S _ ((Finset.card_le_univ _).trans_lt hn)
  intro l _
  refine ⟨fun u hu => (Finset.mem_filter.mp hu).2,?_⟩
  intro x hx hxz hr
  obtain ⟨u,t,hu,hur,htx,hlo,B,hcB,hB,hreach⟩ :=
    T.physical_block hH hx _ k (by omega) hk hr
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (hk.trans_eq hcB.symm)
  have hux := reachable_trans (hreach b hb) (reachable_trans (T.mem_incoming.mp (hB hb)).2.1 htx)
  exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hur,reachable_trans hux hxz,hlo⟩,hux⟩

theorem compressed_descent (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hz : (s,z) ∈ T.important) (hm : 0 < m)
    {δ : ℕ} (hd : T.Dense H s g m (32*δ)) (hδ : 0 < δ)
    {a : V} (pay : T.Pays H s a z δ g) (hza : Reachable T.G z a) (F C q : ℕ)
    (hf : 1 ≤ F) (hg : g < F*δ^3) (hW : (T.incoming H s a (64*F*δ)).card ≤ C*δ)
    (hn : (q^2+1)*C < 2^q) : T.distance H s z < m+2*(32*δ)+4*(32*δ)*q^2 := by
  classical
  by_contra! hhigh
  have ex (l : ℕ) := T.small_net hH pay hza F C (m+4*(32*δ)*l) hδ hf (by omega) hg hW
  choose S hS hnet using ex
  apply T.net_descent hH hc hz (by omega) hd q hhigh S (fun l _ => hnet l)
  apply lt_of_le_of_lt _ hn
  calc
    _ ≤ ∑ l ∈ range (q^2+1), (S l).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ range (q^2+1), C := Finset.sum_le_sum fun l _ => hS l
    _ = _ := by simp
end GreedyShortcuts.ChainDistance.Context
