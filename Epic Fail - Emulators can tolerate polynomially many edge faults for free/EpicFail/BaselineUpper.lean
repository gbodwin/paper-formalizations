import EpicFail.Moore
import EpicFail.GeneralOdd
noncomputable section
open scoped ENNReal
namespace EpicFail.Baseline
open EpicFail.Odd
variable {V : Type*} [DecidableEq V] {E H J : Edges V} {w : Weight V}
  {k d : ℕ} {L : List (Sym2 V)}

def rule (w : Weight V) (k : ℕ) (J : Edges V) (e : Sym2 V) :=
  (2*k-1 : ℕ)*w e < update J w e

theorem spanner (hk : 0 < k) (eq : L.toFinset = E) (w : Weight V) :
    Spanner E (run (rule w k) L) w (2*k-1) := by
  have sub : run (rule w k) L ⊆ E := eq ▸ run_sub _ _
  refine ⟨sub,fun x y => ⟨more_edges sub,stretch (by omega) ?_⟩⟩
  intro u v he
  by_cases h : s(u,v) ∈ run (rule w k) L
  · exact (direct h).trans (le_mul_of_one_le_left' (Nat.one_le_cast.mpr (by omega)))
  obtain ⟨J,hj,no⟩ := skipped (List.mem_toFinset.mp (eq.symm ▸ he)) h
  exact (more_edges hj).trans (le_of_not_gt no)

theorem girth (hn : L.Nodup) (hs : Sorted L w) (k : ℕ) :
    HighGirth (run (rule w k) L) k := by
  intro C sub cy
  by_contra! size
  obtain ⟨e,he,latest⟩ := Finset.exists_max_image C (rank L) (Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 3) cy.min_size))
  have ord := ordered_run (rule w k) hn hs
  have earlier : ∀ a ∈ C.erase e, rank L a < rank L e := by
    intro a ha
    obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
    exact lt_of_le_of_ne (latest _ ha) (fun h => ne (ord.1 (sub ha) (sub he) h))
  have prior' : C.erase e ⊆ prior (run (rule w k) L) (rank L) e :=
    fun a ha => Finset.mem_filter.mpr ⟨sub (Finset.mem_erase.mp ha).2,earlier a ha⟩
  have added := inserted hn (sub he)
  unfold rule at added
  apply added.not_ge
  refine (cy.bypass he prior').trans (sum_cap ?_ ?_)
  · rw [Finset.card_erase_of_mem he]; omega
  · exact fun a ha => ord.2 e (sub he) a (sub (Finset.mem_erase.mp ha).2) (earlier _ ha)

variable [Fintype V]
theorem moore (simple : ∀ x, s(x,x) ∉ E) (g : HighGirth E k)
    (big : Fintype.card V < d^k) : E.card ≤ Fintype.card V * d := by
  refine (peel ?_).trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  intro J sub nonempty dense
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨⟨x,y⟩,rfl⟩ := Three.endpoints e
  have hx : x ∈ vertices J := Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (by simp)⟩
  have sj := fun a h => simple a (sub h)
  have gj : HighGirth J k := fun C sc => g C (sc.trans sub)
  have inj : Set.InjOn (fun l : List V => l.getLastD x) (fans J x x k : Set _) := by
    intro a ha b hb eq
    obtain ⟨p,hp,_⟩ := fan_path sj gj (le_refl _) ha
    obtain ⟨q,hq,_⟩ := fan_path sj gj (le_refl _) hb
    change a.getLastD x = b.getLastD x at eq
    rw [eq] at p
    exact unique sj gj p q hp hq
  exact big.not_ge ((branching dense hx x k).trans
    ((Finset.card_image_of_injOn inj).symm.le.trans (Finset.card_le_univ _)))

theorem upper (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E) (hk : 0 < k) :
    let n := Fintype.card V
    ∃ H, Spanner E H w (2*k-1) ∧ H.card^k ≤ 4^k*n^(k+1) := by
  obtain ⟨L,hn,hs,eq⟩ := sorted_exists E w
  have sp := spanner hk eq w
  let n := Fintype.card V
  obtain ⟨b,low,up⟩ := rounded_power n k hk
  have cap := moore (fun a h => simple a (sp.1 h)) (girth hn hs k)
    (low.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self b) hk.ne'))
  refine ⟨_,sp,(Nat.pow_le_pow_left cap k).trans ?_⟩
  change (n*(b+1))^k ≤ 4^k*n^(k+1)
  by_cases hz : b = 0
  · rw [hz,zero_pow hk.ne'] at low
    simp [show n = 0 by omega,zero_pow hk.ne']
  calc
    _ ≤ (n*(2*b))^k := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = n^k*(2^k*b^k) := by rw [mul_pow,mul_pow]
    _ ≤ n^k*(2^k*(2^k*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ up)
    _ = _ := by rw [pow_succ,← mul_assoc (2^k),← mul_pow]; ring

end EpicFail.Baseline
