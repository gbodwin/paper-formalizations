import OpponentIndifference.Affine
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System
variable {R : System} {P m : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

theorem Strong.mid (h : R.Strong S) (o : IsOpen S) (b : R.Bis S f) : Mid S f := by
  intro x hx
  filter_upwards [near o hx] with t ht
  have r := h.shift ht.2 hx hx ht.1 (by ring)
  linarith [b _ ht.2 x hx,b x hx _ ht.1]

theorem theorem6 (o : IsOpen S) (s : S.OrdConnected) (h : R.Strong S) :
    ∃ m : ℝ, R.Bis S (fun x => m*x) := by
  obtain ⟨f,_,_,b⟩ := h.oi.lemma8.1
  obtain ⟨m,e⟩ := affine s b.continuous (h.mid o b)
  exact ⟨m,fun x hx y hy => (b x hx y hy).trans (e x hx y hy)⟩

theorem corollary1 (h : R.Strong univ) : R.Trivial univ := by
  obtain ⟨m,b⟩ := theorem6 isOpen_univ ordConnected_univ h
  have zero : m = 0 := by
    by_contra hn
    have e := b m⁻¹ trivial 0 trivial
    dsimp only at e
    rw [mul_inv_cancel₀ hn,mul_zero] at e
    linarith [R.bound m⁻¹ 0]
  intro x hx y hy
  rw [b x hx y hy,zero]
  ring

theorem LocalS.linear (p : 0 < P) (h : R.LocalS P) :
    ∃ m : ℝ, R.PBis P (fun x => m*x) := by
  obtain ⟨f,_,b,c⟩ := lemma11 p h.oi
  have mid : Mid univ f := by
    intro x _
    obtain ⟨u,v,t,k⟩ := R.cover p x
    have i := h u v (t.1.trans t.2) k
    exact i.mid isOpen_Ioo (fun y hy z hz => b y z
      (box k (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hz))) x t
  obtain ⟨m,e⟩ := affine ordConnected_univ c.continuousOn mid
  exact ⟨m,fun x y t => (b x y t).trans (e x trivial y trivial)⟩

theorem linearStrong (b : R.PBis P (fun x => m*x)) (k : R.PK P) : R.PS P := by
  obtain ⟨c,hc⟩ := k
  refine ⟨fun x u δ => c*m*(u-x-δ),fun x u y δ a t => ?_⟩
  rw [R.lemma1,hc x y a,b x y a,b u (y+δ) t]
  ring

theorem slope_pos (p : 0 < P) (nt : ¬ R.Trivial univ) (b : R.PBis P (fun x => m*x)) :
    0 < m := by
  have e : m * 0 ≤ m * 1 := b.mono p zero_le_one
  by_contra! hn
  have z : m = 0 := by linarith
  apply nt
  intro x _ y _
  refine (flat (x := x) (y := x) p (R.diag x) ?_ y).1
  intro w cl _
  simp [b x w cl,z]

theorem theorem8 (p : 0 < P) (nt : ¬ R.Trivial univ) :
    R.LocalS P ↔ (∃ m : ℝ, R.PBis P (fun x => m*x)) ∧ R.PK P := by
  refine ⟨fun h => ⟨h.linear p,h.oi.constant p nt⟩,?_⟩
  rintro ⟨⟨m,b⟩,k⟩
  exact (linearStrong b k).localS

theorem lemma17 (p : 0 < P) : R.PS P ↔ R.LocalS P := by
  refine ⟨PS.localS,fun h => ?_⟩
  by_cases t : R.Trivial univ
  · exact t.ps P
  obtain ⟨⟨m,b⟩,k⟩ := (theorem8 p t).mp h
  exact linearStrong b k

theorem linearTI (b : R.PBis P (fun x => m*x)) : R.PTI P := by
  refine ⟨fun t => min 1 (max 0 (m*t+1/2)),fun _ =>
    ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩, fun x y h => ?_⟩
  have e : m*(x-y)+1/2 = R.σ x y := by
    have q := b x y h
    unfold d at q
    linarith
  dsimp only
  rw [e,max_eq_right (R.prob x y).1,min_eq_right (R.prob x y).2]

end OpponentIndifference.System
