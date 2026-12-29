import DenseOutput
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre
open E Cmd
abbrev Node (c : Config) := Vertex (Fin c.n)
def dim (c : Config) := 4*c.n+2
def zone : Place → ℕ | .entry => 0 | .bypass => 1 | .mark => 2 | .exit => 3
def loc {n : ℕ} : Vertex (Fin n) → ℕ
 | .source => 0
 | .sink => 1
 | .part v a => 4*v.val+2+zone a

variable {c : Config} {n : ℕ}
theorem loc_lt (x : Vertex (Fin n)) : loc x < 4*n+2 := by
  cases x with
  | source | sink => simp [loc]
  | part v a => cases a <;> simp [loc,zone] <;> omega

theorem loc_inj : Function.Injective (loc (n:=n)) := by
  intro x y e
  cases x <;> cases y <;> simp [loc] at e <;> try rfl
  all_goals try (exfalso; omega)
  rename_i v a w b
  cases a <;> cases b <;> simp [zone] at e <;> try (exfalso;omega)
  all_goals rw [show v=w from Fin.ext (by omega)]

theorem loc_all (c : Config) (i : Fin (dim c)) : ∃ x : Node c, loc x = i.val := by
  let f : Node c → Fin (dim c) := fun x => ⟨loc x,loc_lt x⟩
  have inj : Function.Injective f := fun _ _ h => loc_inj (congrArg Fin.val h)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin,vertex_count,Fintype.card_fin]; rfl⟩
  obtain ⟨x,hx⟩ := bij.2 i
  exact ⟨x,congrArg Fin.val hx⟩

def addr (c : Config) (x y : Node c) := loc x * dim c + loc y
theorem addr_inj (x y u v : Node c) :
    addr c x y = addr c u v ↔ x = u ∧ y = v := by
  rw [addr,addr,dim,distinct (loc_lt y) (loc_lt v),loc_inj.eq_iff,loc_inj.eq_iff]

theorem matrix_room (c : Config) (hn : 8 ≤ c.n) :
    dim c * dim c ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
  unfold dim
  nlinarith [Nat.mul_le_mul_left (c.n*c.n) hn]

theorem address_ok (c : Config) (hn : 8 ≤ c.n) (x y : Node c) :
    word c (addr c x y) = addr c x y :=
  (space c).fits ((packed (loc_lt x) (loc_lt y)).le.trans (matrix_room c hn))

theorem dim_eval (c : Config) (m : Mem) : nodes.eval c m = dim c := by
  have h := space c
  change word c (word c (word c 4 * word c c.n) + word c 2) = 4*c.n+2
  rw [h.fits (x:=4) (by omega),h.fits (x:=c.n) (by omega),h.fits (x:=2) (by omega),
    h.fits (x:=4*c.n) (by omega),h.fits (x:=4*c.n+2) (by omega)]

theorem arc_eval (hn : 8 ≤ c.n) {m : Mem} {a b : E} {x y : Node c}
    (ax : a.eval c m = loc x) (by' : b.eval c m = loc y) :
    (arc a b).eval c m = addr c x y := by
  have h : loc x * dim c ≤ dim c * dim c := Nat.mul_le_mul_right _ (loc_lt x).le
  rw [arc,evaladd,evalmul,ax,by',dim_eval,(space c).fits (h.trans (matrix_room c hn))]
  exact address_ok c hn x y

theorem width_bound (ok : Valid c) (hn : 8 ≤ c.n) : 0 < slots c ∧ slots c ≤ c.n := by
  unfold slots
  rw [(prepared (space c) ok hn).2.2.1]
  have b := best_spec (8*c.n*c.n) c.n
  exact ⟨b.2.2 1 (by omega) (by nlinarith),b.1⟩
end ShortcutRAM.Dense
