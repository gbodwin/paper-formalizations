import Bands
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {A : P → P → Prop} {k : Nat} {o : Bool}

def Result (o : Bool) (n p k T B : Nat) : Prop :=
  ∃ (Q W : Type) (F : Edge Q W) (A : Q → Q → Prop)
    (u : Rows Q W) (l : List Q) (r : List W) (q M : Nat),
    Mode o A ∧ Data F u l r ∧ Free F A k ∧ u.length ≤ T ∧ T ≤ B*u.length ∧
    l.length ≤ p ∧ Regular u Prod.fst l q M ∧ Regular u Prod.snd r n M

theorem Extraction.result {B : Nat} (h : Extraction E s ps.length vs.length B)
    (mode : Mode o A) (free : Free E A k) :
    Result o vs.length ps.length k s.length B := by
  obtain ⟨u,l,r,scale,q,d,lo,hi,_,_,_,budget,L,R,_,_,safe⟩ := h
  exact ⟨_,_,_,_,u,l,r,q,4*scale,mode,d,safe A k free,hi,lo,budget,L,R⟩

theorem allCutoffs (o : Bool) (n p k j : Nat) (hn : 0 < n) (hp : 0 < p)
    (space : min n p ≤ 2^j) :
    ∃ T, Maximum o n p k T ∧ Result o n p k T ((2*(j+1))*4) := by
  obtain ⟨T,le,opt⟩ := maximumExists o n p k hn
  refine ⟨T,opt,?_⟩
  obtain ⟨Q,W,F,A,u,l,r,mode,d,free,rfl,rfl,rfl⟩ := opt.1
  exact (d.logarithmic (by omega) j space).result (ps := l) (vs := r) mode free

/-- A sufficient growth condition comparing only extremal values at the
same vertex budget and cutoff. No hypothesis about how to split paths. -/
def Drop (o : Bool) (n p k T C D : Nat) :=
  ∀ q U, q*C < p → Feasible o n q k U → D*U + T ≤ D*T

theorem Data.growth (d : Data E s ps vs) (pos : 0 < s.length)
    (mode : Mode o A) (free : Free E A k) {C D j : Nat} (_cp : 0 < C) (dp : 0 < D)
    (exp : 2*D*C ≤ 2^j) (drop : Drop o vs.length ps.length k s.length C D) :
    Extraction E s ps.length vs.length (2*D*j*4) := by
  let a := s.length/(2*D*ps.length) + 1
  let length := mass s Prod.fst
  let heavy := fun q => a*2^j ≤ length q
  let t := select s (fun x => heavy x.1)
  let l := select ps heavy
  have nd : l.Nodup := sub.nodup d.labels
  have fit : ∀ x ∈ t, x.1 ∈ l := fun x hx =>
    sel.mpr ⟨d.row x (sel.mp hx).1,(sel.mp hx).2⟩
  have lower : l.length * (a*2^j) ≤ t.length := by
    apply minimum _ _ _ _ nd
    intro q hq
    have h := (sel.mp hq).2
    rw [fixedRow s heavy h]; exact h
  have pp : 0 < ps.length := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (List.length_pos_iff.mp pos)
    exact List.length_pos_of_mem (d.row x hx)
  have small : l.length*C < ps.length := by
    have le := Nat.mul_le_mul_left l.length (Nat.mul_le_mul_left a exp)
    have cnt : t.length ≤ s.length := sub.length_le
    have ap : 0 < 2*D := by omega
    have big : s.length < 2*D*ps.length*a := Nat.lt_mul_div_succ _ (Nat.mul_pos ap pp)
    have eq : l.length * (a * (2*D*C)) = 2*D*(l.length*C)*a := by
      rw [Nat.mul_comm a,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm l.length (2*D),Nat.mul_assoc (2*D) l.length]
    rw [eq] at le
    have lt := Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.le_trans lower cnt)) big
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right lt)
  let K := fun (q : P) (_ : V) => heavy q
  have aux := d.filtered K
  have feas : Feasible o vs.length l.length k t.length :=
    ⟨P,V,restrict E K,A,t,l,vs,mode,⟨aux.sys,aux.nd,nd,d.vertices,fit,aux.col⟩,
      free.restrictTo K,rfl,rfl,rfl⟩
  have tail := drop _ _ small feas
  let w := fun x : P × V => length x.1
  let tiny := fun x => w x < a
  have loss : 2*D*count s tiny ≤ s.length := by
    have bound : count s tiny ≤ ps.length*(s.length/(2*D*ps.length)) := by
      apply capacity _ Prod.fst _ _ (fun x hx => d.row x (sel.mp hx).1)
      intro q _
      by_cases e : length q < a
      · apply Nat.le_trans (mono sub)
        exact Nat.le_of_lt_succ e
      · have nil : select (select s tiny) (fun x => x.1 = q) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          obtain ⟨h,eq⟩ := sel.mp hx
          have hlt := (sel.mp h).2
          change length x.1 < a at hlt
          rw [eq] at hlt; exact e hlt
        unfold mass count
        rw [nil]; exact Nat.zero_le _
    have le := Nat.mul_le_mul_left (2*D) bound
    rw [← Nat.mul_assoc] at le
    exact Nat.le_trans le (Nat.mul_div_le _ _)
  let mid := fun x => a ≤ w x ∧ w x < a*2^j
  have cover : s.length ≤ t.length + count s tiny + count s mid := by
    let light := fun x : P × V => ¬ heavy x.1
    have split := part s (fun x => heavy x.1)
    change t.length + count s light = s.length at split
    have split' := part (select s light) tiny
    have l1 : count (select s light) tiny ≤ count s tiny := mono sub
    have l2 : count (select s light) (fun x => ¬ tiny x) ≤ count s mid :=
      Nat.le_trans (weaker (Q := mid) (fun x hx h =>
        ⟨Nat.le_of_not_lt h,Nat.lt_of_not_ge (sel.mp hx).2⟩)) (mono sub)
    change _ + _ = count s light at split'
    omega
  have mul := Nat.mul_le_mul_left D cover
  rw [Nat.mul_add,Nat.mul_add] at mul
  rw [Nat.mul_assoc 2] at loss
  obtain ⟨b,top⟩ := interval s w a j
  have bound := Nat.mul_le_mul_left D top
  change D*count s mid ≤ _ at bound
  apply d.bandExtract pos (a := b)
  rw [Nat.mul_assoc (2*D),Nat.mul_assoc 2]
  change s.length ≤ 2*(D*(j*count s (fun x => b ≤ w x ∧ w x < 2*b)))
  omega

theorem ofGrowth (o : Bool) (n p k C D j T : Nat) (opt : Maximum o n p k T) (pos : 0 < T)
    (cp : 0 < C) (dp : 0 < D) (exp : 2*D*C ≤ 2^j) (drop : Drop o n p k T C D) :
    Result o n p k T (2*D*j*4) := by
  obtain ⟨Q,W,F,A,u,l,r,mode,d,free,rfl,rfl,rfl⟩ := opt.1
  exact (d.growth pos mode free cp dp exp drop).result (ps := l) (vs := r) mode free
end Bridge.Clean
