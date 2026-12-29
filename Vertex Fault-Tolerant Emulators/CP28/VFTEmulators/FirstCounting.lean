import VFTEmulators.FirstTree
namespace VFTEmulators.Selective
open Finset Live Length VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [DecidableEq B]
  {k d f b : ℕ} {S : Graph V} (D : View B S k) (τ : ℕ)
  {X : Input V} {hd : 0 < d} {t : Length.Tape V d k}
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}

def Few := ∀ e ∈ D.G, ∀ i : Fin k,
  4*k*(∑ uv ∈ psi D τ i.val e, (rejected D τ i.val e uv).card) ≤ d^i.val

theorem clean (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (few : Few (d := d) D τ) :
    CleanBounds D.G D.π D.F (exclusions D τ) f d := by
  have two (e) (h : e ∈ D.G) : (parents D.π e).card = 2 := by
    change ({leftEnd D.π e,rightEnd D.π e} : Finset V).card = 2
    simp [(record.input_edge e h).1]
  refine ⟨two,fun e h => (record.witness e h).1,?_,?_,?_⟩
  · intro e he
    obtain ⟨_,u,v,_⟩ := record.witness e he
    exact disjoint_left.mpr fun _ m hm =>
      (mem_insert.mp hm).elim (fun eq => u (by unfold leftEnd; rwa [← eq]))
        (fun h => v (by unfold rightEnd; rwa [← mem_singleton.mp h]))
  · intro e he i
    apply le_trans _ (few e he i)
    apply Nat.mul_le_mul_left
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  intro e he i T h
  obtain ⟨uv,_,m⟩ := mem_biUnion.mp h
  obtain ⟨p,g,rfl⟩ := mem_image.mp m
  have h := (mem_sdiff.mp g).1
  rw [Chrono.fresh,now D τ he] at h
  rw [two e he,(mem_filter.mp h).2.1.2.1];omega

variable [Fintype B]
local notation "N" => Fintype.card V

theorem first_count (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (hk : 0 < k) (hd : 0 < d) (df : 4*f ≤ d)
    (few : Few (d := d) D τ)
    (width : 32*k*d*Fintype.card B ≤ 2*D.G.card+32*k*d*N)
    (dense : 16*k*d*N ≤ D.G.card) :
    ∃ T : Finset (Word B), N*d^k ≤ T.card ∧
      ∀ p ∈ T, SALA D.G D.π D.rank D.F k p ∧
        ∃ uv, endsAt D.G D.π p uv ∧ p ∈ chosen D τ k uv := by
  have s : 4*N*d ≤ D.G.card := by
    have z : 1*d*N ≤ k*d*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
    nlinarith only [dense,z]
  have w : 4*k*d*Fintype.card B ≤ D.G.card := by nlinarith only [width,dense]
  obtain ⟨T,lo,h⟩ := Record.clearCount ⟨0,hd⟩ hk df (clean D τ record few)
    (record_loopfree record) D.inj w s record
  refine ⟨T,lo,?_⟩
  intro p m
  obtain ⟨sal,c⟩ := h p m
  obtain ⟨e,x,a⟩ := sal.1
  obtain ⟨y,g⟩ := from_alternating a
  refine ⟨sal,_,⟨x,y,g,rfl⟩,?_⟩
  exact (alternating_info a).1 ▸ admit_piece D τ record ⟨_,sal,.root⟩ g c

omit [Fintype B] in
theorem first_online (D : View B (span X f b hd t) k)
    (real : Realizes X f b hd t D) (book : Finset (Target V)) (r : ℕ)
    (good : t ∉ exception X f b hd book r k)
    (coded : ∀ e ∈ D.G, ∀ i : Fin k, (projectEdge D.π e,psi D τ i.val e) ∈ book)
    (pos : 0 < τ) (lim : 4*k ≤ τ) (big : 16*k*k*r ≤ τ) :
    Few (d := d) D τ := by
  intro e he i
  have h := (repair X f b hd i book r t good D real τ he (coded e he i)).2
  apply h pos (by omega)
  calc
    _ = 16*k*(i.val+1)*r := by ring
    _ ≤ _ := (Nat.mul_le_mul_right r (Nat.mul_le_mul_left (16*k) i.isLt)).trans big
end
end VFTEmulators.Selective
