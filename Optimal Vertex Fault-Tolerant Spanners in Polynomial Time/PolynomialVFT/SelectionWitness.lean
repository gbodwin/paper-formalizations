import PolynomialVFT.ShiftExport
namespace PolynomialVFT.Conditional

theorem append_total (t u : Table) : total (t ++ u) = total t + total u := by
  induction t with
  | nil => simp [total]
  | cons c t ih => simp [total,ih,add_assoc]

theorem total_flat {α : Type} (l : List α) (f : α → Table) (s : ℕ)
    (h : ∀ a ∈ l, total (f a) = s) : total (l.flatMap f) = l.length*s := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.flatMap_cons,append_total,h _ List.mem_cons_self,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),List.length_cons]
    ring

theorem one_extra {q : ℕ} (hq : 0 < q) : total (active q (q+1)) = 2*q := by
  let P := fun c : Cell => c.x/q != c.y/q
  let f := fun (x y : ℕ) => (⟨x,y,if x = y then 0 else 1⟩ : Cell)
  let t := fun x => (((List.range q).map (f x)) ++ [f x q]).filter P
  have he : active q (q+1) = (List.range q).flatMap t ++ t q := by
    simp only [active,fresh,List.range_succ,List.filter_append,List.filter_flatMap,List.map_append,
      List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,t,P,f]
  have hm (x) (hx : x ∈ List.range q) : total (t x) = 1 := by
    have h := List.mem_range.mp hx
    have ht : ((List.range q).map (f x)).filter P = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
      simp [P,f,Nat.div_eq_of_lt h,Nat.div_eq_of_lt (List.mem_range.mp hy)]
    simp [t,List.filter_append,ht,P,f,Nat.div_eq_of_lt h,h.ne,Nat.div_self hq,total]
  have hb : total (t q) = q := by
    have ht : ((List.range q).map (f q)).filter P = (List.range q).map (f q) := by
      apply List.filter_eq_self.mpr
      intro c hc
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
      simp [P,f,Nat.div_eq_of_lt (List.mem_range.mp hy),Nat.div_self hq]
    have hh (l : List ℕ) (h : ∀ y ∈ l, y < q) : total (l.map (f q)) = l.length := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have ha := (h a List.mem_cons_self).ne'
        rw [List.map_cons,total,ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
        simp [f,ha,add_comm]
    unfold t
    rw [List.filter_append,ht,append_total,hh _ (fun _ h => List.mem_range.mp h)]
    simp [P,f,total]
  rw [he,append_total,total_flat _ _ _ hm,hb,List.length_range,mul_one,two_mul]

/-- A composite non-prime-power alphabet, strict small-parameter test,
and every one of the 600 exported maps. Here ceil(log₅₀ 51) = 2. -/
theorem fifty : Nat.clog 50 51 = 2 ∧
    Delivered 50 51 600 1 25 (make 50 51 2) := by
  refine ⟨by decide,?_⟩
  have h : passes 50 51 1 600 25 := by
    unfold passes
    rw [one_extra (q := 50) (by decide)]
    rw [show 600 = 50*12 by decide, pow_mul,pow_mul]
    decide
  have hb : bits 50 51 = 1 := by decide
  unfold make construct
  rw [hb]
  exact delivery (by decide) (by decide) (by decide) (by decide) (by decide) h
end PolynomialVFT.Conditional
