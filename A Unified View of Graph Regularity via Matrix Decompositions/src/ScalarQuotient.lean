import ScalarDivide
namespace GraphRegularity.Gate.Divider
theorem digitT (k : Bool) (x q a b : Tape) (h : a.length = b.length) (p : val a < val b) :
    ∃ (f : Bool) (v : Tape), v.length = b.length ∧ val v < val b ∧
      f.toNat*val b + val v = k.toNat + 2*val a ∧
      Trace step (2*b.length+3) (.run (k::x) q a b) (.run x (f::q) v b) := by
  obtain ⟨i,d,l,r,hl,hr,u,v,t⟩ := subT x q (k::a) b false [] [] [] (by simp [h])
  let f := i || !d
  simp only [List.append_nil] at t
  have y := backT x q f l.reverse b.reverse r.reverse [] [] (by simp [hl]) (by simp [hr])
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at y
  have low := Mag.magnitude l
  have high := Mag.magnitude r
  rw [hl] at low
  rw [hr] at high
  rw [val] at u
  have bit : k.toNat ≤ 1 := by cases k <;> decide
  refine ⟨f,if f then r else l,by split <;> assumption,?_,?_,?_⟩
  · cases i <;> cases d <;> simp [f] at u v ⊢ <;> omega
  · cases i <;> cases d <;> simp [f] at u v ⊢ <;> omega
  · rw [show 2*b.length+3 = b.length+1+(b.length+1)+1 by omega]
    exact .cons rfl (t.trans y)

theorem loopT (x q a b : Tape) (h : a.length = b.length) (p : val a < val b) :
    ∃ u v : Tape, u.length = q.length+x.length ∧ v.length = b.length ∧ val v < val b ∧
      val u*val b + val v = (val q*val b + val a)*2^x.length + val x.reverse ∧
      Trace step (x.length*(2*b.length+3)+1) (.run x q a b) (.done u v b) := by
  induction x generalizing q a with
  | nil => exact ⟨q,a,rfl,h,p,by simp [val],by simp only [List.length_nil,zero_mul]; exact .cons rfl (.refl _)⟩
  | cons k x ih =>
    obtain ⟨f,v,lv,pv,eq,t⟩ := digitT k x q a b h p
    obtain ⟨u,r,lu,lr,pr,z,g⟩ := ih (f::q) v lv pv
    refine ⟨u,r,by simp only [List.length_cons] at lu ⊢; omega,lr,pr,?_,?_⟩
    · rw [z,val,List.length_cons,List.reverse_cons,endBit,List.length_reverse,pow_succ]
      rw [show (f.toNat + 2*val q)*val b+val v = k.toNat+2*val a+2*val q*val b by
        rw [← eq]; ring]
      ring
    · rw [List.length_cons,Nat.succ_mul,add_comm (x.length*_),
        add_assoc (2*b.length+3)]
      exact t.trans g

def budget (w : ℕ) := w+1+(w*(2*w+3)+1)
theorem division (a b : Tape) (h : a.length = b.length) (p : 0 < val b) :
    ∃ q r : Tape, q.length = b.length ∧ r.length = b.length ∧
      val q = val a / val b ∧ val r = val a % val b ∧
      Trace step (budget b.length) (.init a b [] []) (.done q r b) := by
  have z (n : ℕ) : val (List.replicate n false) = 0 := by
    induction n <;> simp [List.replicate_succ,val, *]
  have t := initT a b [] []
  simp only [List.append_nil,h] at t
  obtain ⟨q,r,lq,lr,hr,e,u⟩ := loopT a.reverse [] (List.replicate b.length false) b
    (by simp) (by rwa [z])
  simp only [List.length_nil,List.length_reverse,List.reverse_reverse,val,z,h,zero_mul,zero_add] at lq e u
  refine ⟨q,r,lq,lr,?_,?_,t.trans u⟩
  · rw [← e,mul_comm (val q),Nat.mul_add_div p,Nat.div_eq_of_lt hr,add_zero]
  · rw [← e,mul_comm (val q),Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
end GraphRegularity.Gate.Divider
