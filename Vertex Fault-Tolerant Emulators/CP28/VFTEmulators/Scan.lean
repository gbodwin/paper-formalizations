import VFTEmulators.Decision
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {x y : V}
    {W : Sym2 V → ℝ≥0∞} {k f d : ℕ} {e : Sym2 V} {s : Ledger V}
local notation "N" => Fintype.card V

def bound (G : Graph V) (k d : ℕ) := G.card*(2*(k*(16*k*d)^(k-1)))+1

def Good (G : Graph V) (f k d : ℕ) (s : Ledger V) :=
  Recorded G unitW (4*k*f) (2*k-1) (bound G k d) (localCharges (16*k*d) k) s ∧
  s.1.toFinset ⊆ G ∧ s.1.Nodup ∧
  ∀ x y, s(x,y) ∈ s.1 → Adj G x y ∧ ∃ (u : Ledger V) (r : List (Sym2 V)) (F : Finset V),
    s.1 = u.1 ++ s(x,y) :: r ∧
    Recorded G unitW (4*k*f) (2*k-1) (bound G k d) (localCharges (16*k*d) k) u ∧
    forces G u.1.toFinset unitW (4*k*f) (2*k-1) x y F ∧
    ∑ p ∈ feasible u.1.toFinset F x y k, u.2 p < 4*k*f*d^(k-1)

theorem good_add (h : Good G f k d s) (g : Adj G x y) (fresh : s(x,y) ∉ s.1.toFinset)
    (low : value s.1.toFinset x y k (d^(k-1)) s.2 < 4*k*f*d^(k-1)) :
    Good G f k d (book (localCharges (16*k*d) k) s s(x,y)) := by
  obtain ⟨F,sz,hx,hy,far,lt⟩ := insert_case g.1 fresh low
  have force : forces G s.1.toFinset unitW (4*k*f) (2*k-1) x y F := by
    refine ⟨sz,hx,hy,?_⟩
    rw [unitW,mul_one]
    exact far.trans_le (hop_lower ..)
  have need : needed G unitW (4*k*f) (2*k-1) (bound G k d) s s(x,y) := by
    refine ⟨x,y,F,rfl,g,force,?_⟩
    apply Nat.lt_succ_of_le
    apply (sum_le_sum_of_subset (subset_univ _)).trans
    rw [settled h.1]
    exact (issued_bound _).trans (Nat.mul_le_mul_right _ (card_le_card h.2.1))
  refine ⟨.add h.1 need,?_,?_,?_⟩
  · simpa [book] using insert_subset g.2 h.2.1
  · simp at fresh
    exact List.nodup_append.mpr ⟨h.2.2.1,by simp,by simp; grind⟩
  intro a b m
  change s(a,b) ∈ s.1 ++ [s(x,y)] at m
  rcases List.mem_append.mp m with old|new
  · obtain ⟨adj,u,r,A,eq,r0,w,l⟩ := h.2.2.2 a b old
    exact ⟨adj,u,r ++ [s(x,y)],A,by simp [book,eq],r0,w,l⟩
  rcases Sym2.eq_iff.mp (List.mem_singleton.mp new) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨g,s,[],F,rfl,h.1,force,lt⟩
  refine ⟨g.rev,s,[],F,by simp [book,Sym2.eq_swap],h.1,⟨sz,hy,hx,?_⟩,?_⟩
  · rw [unitW,mul_one]
    exact (far.trans_eq (reverse_cost (w := unitW) (fun _ _ => rfl) s.1.toFinset b a)).trans_le
      (hop_lower ..)
  rw [reverse_set]
  exact lt

def advance (f k d : ℕ) (s : Ledger V) (e : Sym2 V) : Ledger V × ℕ :=
  let p := orientation e
  let w := price (d^(k-1)) s.2
  let out := graphCover s.1.toFinset p.1 p.2 k w
  if p.1 = p.2 then (s,0) else
    (if ∑ i ∈ out.1, w i < 4*k*f*d^(k-1) then book (localCharges (16*k*d) k) s e else s,out.2)

theorem step_valid (hk : 0 < k) (h : Good G f k d s) (mem : e ∈ G)
    (fresh : e ∉ s.1.toFinset) (light : ∀ a ∈ s.1.toFinset, W a ≤ W e) :
    let q := advance f k d s e
    Good G f k d q.1 ∧ resolved G (undirected W) f (2*k-1) (f*d^(k-1)) q.1 e ∧
    s.1.toFinset ⊆ q.1.1.toFinset ∧ s.2 ≤ q.1.2 ∧ q.1.1.toFinset ⊆ insert e s.1.toFinset ∧
    q.2 ≤ coverBound N k := by
  generalize eq : orientation e = p
  have edgeEq := orient_eq e
  rw [eq] at edgeEq
  dsimp only [advance]
  rw [eq]
  rw [← edgeEq] at mem fresh light ⊢
  split
  · rename_i same
    refine ⟨h,?_,Subset.rfl,le_rfl,subset_insert ..,Nat.zero_le _⟩
    intro F _ a b eq' _ _ adj
    rcases Sym2.eq_iff.mp eq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact (adj.1 (by grind)).elim
  rename_i ne
  have g : Adj G p.1 p.2 := ⟨ne,mem⟩
  have work := (graph_certificate ne fresh k (price (d^(k-1)) s.2)).1
  split
  · rename_i take
    refine ⟨good_add h g fresh take,?_,by simp [book],?_,by simp [book],work⟩
    · intro F _ a b eq' ha hb adj
      have kept : Adj (s.1 ++ [s(p.1,p.2)]).toFinset a b := ⟨adj.1,by simp [eq']⟩
      have pos : (1 : ℝ≥0∞) ≤ ↑(2*k-1 : ℕ) := by exact_mod_cast (show 1 ≤ 2*k-1 by omega)
      exact .inl ((edge _ ha hb kept).trans ((edge _ ha hb adj).trans
        (le_mul_of_one_le_left zero_le pos)))
    intro p
    exact Nat.le_add_right _ _
  rename_i high
  exact ⟨h,skip_resolved hk h.2.1 light g fresh (le_of_not_gt high),
    Subset.rfl,le_rfl,subset_insert ..,work⟩

end
end VFTEmulators.Dual
