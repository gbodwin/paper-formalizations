import Grid
import Mathlib.Data.Nat.Sqrt
namespace BH

def Undirected {V : Type} (G : Graph V) : Prop :=
  ∀ u v c, G u v c → G v u c ∧ 0 < c ∧ u ≠ v ∧ ∀ c', G u v c' → c = c'

theorem undirected_grid {V : Type} (k w : ℕ) (h r : V → ℕ) : Undirected (grid k w h r) := by
  intro u v c hc
  refine ⟨Or.symm hc, ?_, ?_, ?_⟩
  · rcases hc with ⟨_,x,_,rfl⟩|⟨_,x,_,rfl⟩ <;> apply positive
  · intro eq
    subst v
    rcases hc with ⟨hl,_⟩|⟨hl,_⟩ <;> omega
  · intro c' hc'
    rcases hc with ⟨hl,x,hx,rfl⟩|⟨hl,x,hx,rfl⟩ <;>
      rcases hc' with ⟨hl',y,hy,rfl⟩|⟨hl',y,hy,rfl⟩ <;> first | omega | rw [show x=y by omega]

def Hard (n p : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Graph V), Fintype.card V = n ∧ Undirected G ∧
    ∀ (H : Finset (V × V)) D, H.card ≤ p → Exact G H D → n ≤ 16*((10*p).sqrt+1)*D

theorem dense (n p : ℕ) (hn : 2 ≤ n) (hb : n ≤ 16*((10*p).sqrt+1)) : Hard n p := by
  let G : Graph (Fin n) := fun u v c => u ≠ v ∧ c = 1
  have und : Undirected G := by
    intro u v c e
    exact ⟨⟨Ne.symm e.1,e.2⟩,e.2.symm ▸ (by decide : (0:ℤ)<1),e.1,fun _ e' => e.2.trans e'.2.symm⟩
  refine ⟨Fin n,inferInstance,G,Fintype.card_fin n,und,?_⟩
  intro H D _ sol
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have ne : u ≠ v := by simp [u,v]
  have pos {x y c m} (a : Walk G x y c m) : 0 ≤ c := by
    induction a with
    | nil => omega
    | cons he _ ih => have := he.2; omega
  have sh : Shortest G u v 1 := by
    refine ⟨⟨1,?_⟩,?_⟩
    · exact Walk.cons (w:=1) (c:=0) (v:=v) ⟨ne,rfl⟩ (.nil v)
    intro c m a
    generalize hx : u = x at a
    cases a with
    | nil => contradiction
    | cons he q => have := he.2; have := pos q; omega
  obtain ⟨m,hm,q⟩ := sol.2 _ _ _ sh
  have hd : 1 ≤ D := by
    by_contra! h
    have : m = 0 := by omega
    subst m
    have same {x y c} (a : Walk (Aug G H) x y c 0) : x = y := by cases a; rfl
    exact ne (same q)
  exact hb.trans (Nat.le_mul_of_pos_right _ hd)

theorem exact_lower (n p : ℕ) (hn : 2 ≤ n) : Hard n p := by
  let w := (10*p).sqrt+1
  have hw : 0 < w := Nat.succ_pos _
  have hp : 10*p < w*w := Nat.lt_succ_sqrt _
  by_cases hb : n ≤ 16*w
  · exact dense n p hn hb
  let k := (n/(4*w)).log2
  let L := 2^k
  have hw4 : 0 < 4*w := by omega
  have hq : 0 < n/(4*w) := Nat.div_pos (by omega) hw4
  have hl : L ≤ n/(4*w) := Nat.log2_self_le hq.ne'
  have hlp : 0 < L := Nat.two_pow_pos _
  have hhi : n < (L*2)*(4*w) := by
    apply (Nat.div_lt_iff_lt_mul hw4).mp
    unfold L k
    rw [← pow_succ]
    exact Nat.lt_log2_self
  have hsize : (L+1)*(2*w) ≤ n := by
    have := (Nat.le_div_iff_mul_le hw4).mp hl
    nlinarith
  let V := (Fin (L+1) × Fin (2*w)) ⊕ Fin (n-(L+1)*(2*w))
  let h : V → ℕ := Sum.elim (fun v => v.1.val) (fun _ => 0)
  let r : V → ℕ := Sum.elim (fun v => v.2.val) (fun _ => 0)
  have hh : ∀ v, h v ≤ 2^k := by
    rintro (⟨i,y⟩|_)
    · exact Nat.le_of_lt_succ i.isLt
    · exact Nat.zero_le _
  have full : ∀ i ≤ 2^k, ∀ y < 2*w, ∃ v, h v = i ∧ r v = y :=
    fun i hi y hy => ⟨Sum.inl (⟨i,Nat.lt_succ_of_le hi⟩,⟨y,hy⟩),rfl,rfl⟩
  have card : Fintype.card V = n := by
    simp [V,Fintype.card_sum,Fintype.card_prod,Nat.add_sub_of_le hsize]
  refine ⟨V,inferInstance,grid k w h r,card,undirected_grid _ _ _ _,?_⟩
  intro H D budget sol
  have gl := grid_lower k w h r hh full D H sol
  have hsmall : H.card*10 ≤ w*w := by omega
  have hLD : L ≤ 2*D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hw hw)
    change w*w*L ≤ w*w*D + H.card*(5*L) at gl
    linarith only [gl,Nat.mul_le_mul_right L hsmall]
  change n ≤ 16*w*D
  linarith only [hhi,Nat.mul_le_mul_right w hLD]

end BH
#print axioms BH.exact_lower
