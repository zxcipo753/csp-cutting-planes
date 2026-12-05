import Trace
noncomputable section
open CohProof MvPolynomial
namespace CohProof.TriangleReplay
abbrev V := Fin 6
private def x (i : V) : Poly V := X i
private theorem linearTerm (c : ℤ) (p : Poly V) (h : p.totalDegree ≤ 1) : ((c : Poly V)*p).totalDegree ≤ 1 := by
  apply (totalDegree_mul _ _).trans
  rw [show (c:Poly V) = C c by simp, totalDegree_C, zero_add]; exact h
def trianglePremises : List (Poly V) := [
  ((-1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 1),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 1),
  ((-1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 2) + ((1:ℤ) : CohProof.Poly V) * (x 3),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 2) + ((-1:ℤ) : CohProof.Poly V) * (x 3),
  ((-1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 4) + ((1:ℤ) : CohProof.Poly V) * (x 5),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 5),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 2),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1) + ((-1:ℤ) : CohProof.Poly V) * (x 3),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 2) + ((-1:ℤ) : CohProof.Poly V) * (x 4),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 5),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 4),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1) + ((-1:ℤ) : CohProof.Poly V) * (x 5),
  ((1:ℤ) : CohProof.Poly V) * (x 0),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0),
  ((1:ℤ) : CohProof.Poly V) * (x 1),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1),
  ((1:ℤ) : CohProof.Poly V) * (x 2),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 2),
  ((1:ℤ) : CohProof.Poly V) * (x 3),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 3),
  ((1:ℤ) : CohProof.Poly V) * (x 4),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 4),
  ((1:ℤ) : CohProof.Poly V) * (x 5),
  ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 5)]
private abbrev F := trianglePremises
private def t0 : Tape V := []
private theorem ok0 : Checked 2 F t0 0 := .nil
private def p0 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0)
private def t1 : Tape V := (.input 12,p0)::t0
private theorem ok1 : Checked 2 F t1 1 := by
  apply Checked.push ok0
  exact .input (by rfl)
private def p1 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0)
private def t2 : Tape V := (.input 13,p1)::t1
private theorem ok2 : Checked 2 F t2 2 := by
  apply Checked.push ok1
  exact .input (by rfl)
private def p2 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 1)
private def t3 : Tape V := (.input 0,p2)::t2
private theorem ok3 : Checked 2 F t3 3 := by
  apply Checked.push ok2
  exact .input (by rfl)
private def p3 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 1)
private def t4 : Tape V := (.input 1,p3)::t3
private theorem ok4 : Checked 2 F t4 4 := by
  apply Checked.push ok3
  exact .input (by rfl)
private def p4 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 2) + ((1:ℤ) : CohProof.Poly V) * (x 3)
private def t5 : Tape V := (.input 2,p4)::t4
private theorem ok5 : Checked 2 F t5 5 := by
  apply Checked.push ok4
  exact .input (by rfl)
private def p5 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 2)
private def t6 : Tape V := (.input 17,p5)::t5
private theorem ok6 : Checked 2 F t6 6 := by
  apply Checked.push ok5
  exact .input (by rfl)
private def p6 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 2) + ((-1:ℤ) : CohProof.Poly V) * (x 3)
private def t7 : Tape V := (.input 3,p6)::t6
private theorem ok7 : Checked 2 F t7 7 := by
  apply Checked.push ok6
  exact .input (by rfl)
private def p7 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 4) + ((1:ℤ) : CohProof.Poly V) * (x 5)
private def t8 : Tape V := (.input 4,p7)::t7
private theorem ok8 : Checked 2 F t8 8 := by
  apply Checked.push ok7
  exact .input (by rfl)
private def p8 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t9 : Tape V := (.input 21,p8)::t8
private theorem ok9 : Checked 2 F t9 9 := by
  apply Checked.push ok8
  exact .input (by rfl)
private def p9 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t10 : Tape V := (.input 5,p9)::t9
private theorem ok10 : Checked 2 F t10 10 := by
  apply Checked.push ok9
  exact .input (by rfl)
private def p10 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 1)
private def t11 : Tape V := (.input 14,p10)::t10
private theorem ok11 : Checked 2 F t11 11 := by
  apply Checked.push ok10
  exact .input (by rfl)
private def p11 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 2)
private def t12 : Tape V := (.input 16,p11)::t11
private theorem ok12 : Checked 2 F t12 12 := by
  apply Checked.push ok11
  exact .input (by rfl)
private def p12 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 3)
private def t13 : Tape V := (.input 18,p12)::t12
private theorem ok13 : Checked 2 F t13 13 := by
  apply Checked.push ok12
  exact .input (by rfl)
private def p13 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0 * x 2)
private def t14 : Tape V := (.literal 12 (2 : V),p13)::t13
private theorem ok14 : Checked 2 F t14 14 := by
  apply Checked.push ok13
  have h : p13 = p0*X (2:V) := by unfold p13 p0 x; ring
  rw [h]
  apply Valid.literal _ (p := p0) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p0.totalDegree ≤ 1 := by
    unfold p0 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p14 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3)
private def t15 : Tape V := (.literal 3 (3 : V),p14)::t14
private theorem ok15 : Checked 2 F t15 15 := by
  apply Checked.push ok14
  have h : p14 = p10*X (3:V) := by unfold p14 p10 x; ring
  rw [h]
  apply Valid.literal _ (p := p10) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p10.totalDegree ≤ 1 := by
    unfold p10 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p15 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0 * x 4)
private def t16 : Tape V := (.literal 14 (4 : V),p15)::t15
private theorem ok16 : Checked 2 F t16 16 := by
  apply Checked.push ok15
  have h : p15 = p0*X (4:V) := by unfold p15 p0 x; ring
  rw [h]
  apply Valid.literal _ (p := p0) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p0.totalDegree ≤ 1 := by
    unfold p0 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p16 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5)
private def t17 : Tape V := (.literal 5 (5 : V),p16)::t16
private theorem ok17 : Checked 2 F t17 17 := by
  apply Checked.push ok16
  have h : p16 = p10*X (5:V) := by unfold p16 p10 x; ring
  rw [h]
  apply Valid.literal _ (p := p10) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p10.totalDegree ≤ 1 := by
    unfold p10 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p17 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4)
private def t18 : Tape V := (.literal 5 (4 : V),p17)::t17
private theorem ok18 : Checked 2 F t18 18 := by
  apply Checked.push ok17
  have h : p17 = p11*X (4:V) := by unfold p17 p11 x; ring
  rw [h]
  apply Valid.literal _ (p := p11) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p11.totalDegree ≤ 1 := by
    unfold p11 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p18 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t19 : Tape V := (.literal 5 (5 : V),p18)::t18
private theorem ok19 : Checked 2 F t19 19 := by
  apply Checked.push ok18
  have h : p18 = p12*X (5:V) := by unfold p18 p12 x; ring
  rw [h]
  apply Valid.literal _ (p := p12) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p12.totalDegree ≤ 1 := by
    unfold p12 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p19 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 3)
private def t20 : Tape V := (.literal 15 (3 : V),p19)::t19
private theorem ok20 : Checked 2 F t20 20 := by
  apply Checked.push ok19
  have h : p19 = p3*X (3:V) := by unfold p19 p3 x; ring
  rw [h]
  apply Valid.literal _ (p := p3) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p3.totalDegree ≤ 1 := by
    unfold p3 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p20 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3)
private def t21 : Tape V := (.literal 17 (3 : V),p20)::t20
private theorem ok21 : Checked 2 F t21 21 := by
  apply Checked.push ok20
  have h : p20 = p2*X (3:V) := by unfold p20 p2 x; ring
  rw [h]
  apply Valid.literal _ (p := p2) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p2.totalDegree ≤ 1 := by
    unfold p2 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p21 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 3)
private def t22 : Tape V := (.literal 14 (0 : V),p21)::t21
private theorem ok22 : Checked 2 F t22 22 := by
  apply Checked.push ok21
  have h : p21 = p6*X (0:V) := by unfold p21 p6 x; ring
  rw [h]
  apply Valid.literal _ (p := p6) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p6.totalDegree ≤ 1 := by
    unfold p6 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p22 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 3)
private def t23 : Tape V := (.literal 17 (0 : V),p22)::t22
private theorem ok23 : Checked 2 F t23 23 := by
  apply Checked.push ok22
  have h : p22 = p4*X (0:V) := by unfold p22 p4 x; ring
  rw [h]
  apply Valid.literal _ (p := p4) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p4.totalDegree ≤ 1 := by
    unfold p4 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p23 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 5)
private def t24 : Tape V := (.literal 19 (5 : V),p23)::t23
private theorem ok24 : Checked 2 F t24 24 := by
  apply Checked.push ok23
  have h : p23 = p3*X (5:V) := by unfold p23 p3 x; ring
  rw [h]
  apply Valid.literal _ (p := p3) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p3.totalDegree ≤ 1 := by
    unfold p3 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p24 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t25 : Tape V := (.literal 21 (5 : V),p24)::t24
private theorem ok25 : Checked 2 F t25 25 := by
  apply Checked.push ok24
  have h : p24 = p2*X (5:V) := by unfold p24 p2 x; ring
  rw [h]
  apply Valid.literal _ (p := p2) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p2.totalDegree ≤ 1 := by
    unfold p2 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p25 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 5)
private def t26 : Tape V := (.literal 15 (0 : V),p25)::t25
private theorem ok26 : Checked 2 F t26 26 := by
  apply Checked.push ok25
  have h : p25 = p9*X (0:V) := by unfold p25 p9 x; ring
  rw [h]
  apply Valid.literal _ (p := p9) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p9.totalDegree ≤ 1 := by
    unfold p9 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p26 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 5)
private def t27 : Tape V := (.literal 18 (0 : V),p26)::t26
private theorem ok27 : Checked 2 F t27 27 := by
  apply Checked.push ok26
  have h : p26 = p7*X (0:V) := by unfold p26 p7 x; ring
  rw [h]
  apply Valid.literal _ (p := p7) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p7.totalDegree ≤ 1 := by
    unfold p7 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p27 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 4)
private def t28 : Tape V := (.literal 20 (4 : V),p27)::t27
private theorem ok28 : Checked 2 F t28 28 := by
  apply Checked.push ok27
  have h : p27 = p6*X (4:V) := by unfold p27 p6 x; ring
  rw [h]
  apply Valid.literal _ (p := p6) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p6.totalDegree ≤ 1 := by
    unfold p6 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p28 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t29 : Tape V := (.literal 23 (4 : V),p28)::t28
private theorem ok29 : Checked 2 F t29 29 := by
  apply Checked.push ok28
  have h : p28 = p4*X (4:V) := by unfold p28 p4 x; ring
  rw [h]
  apply Valid.literal _ (p := p4) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p4.totalDegree ≤ 1 := by
    unfold p4 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p29 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t30 : Tape V := (.literal 19 (3 : V),p29)::t29
private theorem ok30 : Checked 2 F t30 30 := by
  apply Checked.push ok29
  have h : p29 = p9*X (3:V) := by unfold p29 p9 x; ring
  rw [h]
  apply Valid.literal _ (p := p9) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p9.totalDegree ≤ 1 := by
    unfold p9 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p30 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t31 : Tape V := (.literal 22 (3 : V),p30)::t30
private theorem ok31 : Checked 2 F t31 31 := by
  apply Checked.push ok30
  have h : p30 = p7*X (3:V) := by unfold p30 p7 x; ring
  rw [h]
  apply Valid.literal _ (p := p7) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p7.totalDegree ≤ 1 := by
    unfold p7 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p31 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 2)
private def t32 : Tape V := (.input 6,p31)::t31
private theorem ok32 : Checked 2 F t32 32 := by
  apply Checked.push ok31
  exact .input (by rfl)
private def p32 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2)
private def t33 : Tape V := (.literal 26 (0 : V),p32)::t32
private theorem ok33 : Checked 2 F t33 33 := by
  apply Checked.push ok32
  have h : p32 = p5*X (0:V) := by unfold p32 p5 x; ring
  rw [h]
  apply Valid.literal _ (p := p5) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p5.totalDegree ≤ 1 := by
    unfold p5 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p33 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((1:ℤ) : CohProof.Poly V) * (x 2)
private def t34 : Tape V := (.literal 31 (2 : V),p33)::t33
private theorem ok34 : Checked 2 F t34 34 := by
  apply Checked.push ok33
  have h : p33 = p1*X (2:V) := by unfold p33 p1 x; ring
  rw [h]
  apply Valid.literal _ (p := p1) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p1.totalDegree ≤ 1 := by
    unfold p1 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p34 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((-1:ℤ) : CohProof.Poly V) * (x 2)
private def t35 : Tape V := (.add 2 1,p34)::t34
private theorem ok35 : Checked 2 F t35 35 := by
  apply Checked.push ok34
  have h : p34 = p31 + p32 := by unfold p34 p31 p32; ring
  rw [h]
  exact .add rfl rfl
private def p35 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 2)
private def t36 : Tape V := (.add 0 1,p35)::t35
private theorem ok36 : Checked 2 F t36 36 := by
  apply Checked.push ok35
  have h : p35 = p34 + p33 := by unfold p35 p34 p33; ring
  rw [h]
  exact .add rfl rfl
private def p36 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2)
private def t37 : Tape V := (.divide 0 2 1,p36)::t36
private theorem ok37 : Checked 2 F t37 42 := by
  apply Checked.push ok36
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t36 0 = some p35 from rfl]
  congr 1
  unfold p35 p36
  ring
private def p37 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1) + ((-1:ℤ) : CohProof.Poly V) * (x 3)
private def t38 : Tape V := (.input 7,p37)::t37
private theorem ok38 : Checked 2 F t38 43 := by
  apply Checked.push ok37
  exact .input (by rfl)
private def p38 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 3)
private def t39 : Tape V := (.input 19,p38)::t38
private theorem ok39 : Checked 2 F t39 44 := by
  apply Checked.push ok38
  exact .input (by rfl)
private def p39 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 1) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3)
private def t40 : Tape V := (.literal 0 (1 : V),p39)::t39
private theorem ok40 : Checked 2 F t40 45 := by
  apply Checked.push ok39
  have h : p39 = p38*X (1:V) := by unfold p39 p38 x; ring
  rw [h]
  apply Valid.literal _ (p := p38) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p38.totalDegree ≤ 1 := by
    unfold p38 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p40 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1)
private def t41 : Tape V := (.input 15,p40)::t40
private theorem ok41 : Checked 2 F t41 46 := by
  apply Checked.push ok40
  exact .input (by rfl)
private def p41 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 3)
private def t42 : Tape V := (.literal 0 (3 : V),p41)::t41
private theorem ok42 : Checked 2 F t42 47 := by
  apply Checked.push ok41
  have h : p41 = p40*X (3:V) := by unfold p41 p40 x; ring
  rw [h]
  apply Valid.literal _ (p := p40) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p40.totalDegree ≤ 1 := by
    unfold p40 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p42 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3)
private def t43 : Tape V := (.add 4 2,p42)::t42
private theorem ok43 : Checked 2 F t43 48 := by
  apply Checked.push ok42
  have h : p42 = p37 + p39 := by unfold p42 p37 p39; ring
  rw [h]
  exact .add rfl rfl
private def p43 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 1 * x 3)
private def t44 : Tape V := (.add 0 1,p43)::t43
private theorem ok44 : Checked 2 F t44 49 := by
  apply Checked.push ok43
  have h : p43 = p42 + p41 := by unfold p43 p42 p41; ring
  rw [h]
  exact .add rfl rfl
private def p44 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3)
private def t45 : Tape V := (.divide 0 2 1,p44)::t44
private theorem ok45 : Checked 2 F t45 55 := by
  apply Checked.push ok44
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t44 0 = some p43 from rfl]
  congr 1
  unfold p43 p44
  ring
private def p45 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t46 : Tape V := (.input 10,p45)::t45
private theorem ok46 : Checked 2 F t46 56 := by
  apply Checked.push ok45
  exact .input (by rfl)
private def p46 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4)
private def t47 : Tape V := (.literal 37 (0 : V),p46)::t46
private theorem ok47 : Checked 2 F t47 57 := by
  apply Checked.push ok46
  have h : p46 = p8*X (0:V) := by unfold p46 p8 x; ring
  rw [h]
  apply Valid.literal _ (p := p8) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p8.totalDegree ≤ 1 := by
    unfold p8 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p47 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 4)
private def t48 : Tape V := (.literal 45 (4 : V),p47)::t47
private theorem ok48 : Checked 2 F t48 58 := by
  apply Checked.push ok47
  have h : p47 = p1*X (4:V) := by unfold p47 p1 x; ring
  rw [h]
  apply Valid.literal _ (p := p1) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p1.totalDegree ≤ 1 := by
    unfold p1 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p48 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t49 : Tape V := (.add 2 1,p48)::t48
private theorem ok49 : Checked 2 F t49 59 := by
  apply Checked.push ok48
  have h : p48 = p45 + p46 := by unfold p48 p45 p46; ring
  rw [h]
  exact .add rfl rfl
private def p49 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 4)
private def t50 : Tape V := (.add 0 1,p49)::t49
private theorem ok50 : Checked 2 F t50 60 := by
  apply Checked.push ok49
  have h : p49 = p48 + p47 := by unfold p49 p48 p47; ring
  rw [h]
  exact .add rfl rfl
private def p50 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4)
private def t51 : Tape V := (.divide 0 2 1,p50)::t50
private theorem ok51 : Checked 2 F t51 66 := by
  apply Checked.push ok50
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t50 0 = some p49 from rfl]
  congr 1
  unfold p49 p50
  ring
private def p51 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t52 : Tape V := (.input 11,p51)::t51
private theorem ok52 : Checked 2 F t52 67 := by
  apply Checked.push ok51
  exact .input (by rfl)
private def p52 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t53 : Tape V := (.input 23,p52)::t52
private theorem ok53 : Checked 2 F t53 68 := by
  apply Checked.push ok52
  exact .input (by rfl)
private def p53 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 1) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5)
private def t54 : Tape V := (.literal 0 (1 : V),p53)::t53
private theorem ok54 : Checked 2 F t54 69 := by
  apply Checked.push ok53
  have h : p53 = p52*X (1:V) := by unfold p53 p52 x; ring
  rw [h]
  apply Valid.literal _ (p := p52) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p52.totalDegree ≤ 1 := by
    unfold p52 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p54 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 5)
private def t55 : Tape V := (.literal 13 (5 : V),p54)::t54
private theorem ok55 : Checked 2 F t55 70 := by
  apply Checked.push ok54
  have h : p54 = p40*X (5:V) := by unfold p54 p40 x; ring
  rw [h]
  apply Valid.literal _ (p := p40) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p40.totalDegree ≤ 1 := by
    unfold p40 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p55 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t56 : Tape V := (.add 3 1,p55)::t55
private theorem ok56 : Checked 2 F t56 71 := by
  apply Checked.push ok55
  have h : p55 = p51 + p53 := by unfold p55 p51 p53; ring
  rw [h]
  exact .add rfl rfl
private def p56 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 1 * x 5)
private def t57 : Tape V := (.add 0 1,p56)::t56
private theorem ok57 : Checked 2 F t57 72 := by
  apply Checked.push ok56
  have h : p56 = p55 + p54 := by unfold p56 p55 p54; ring
  rw [h]
  exact .add rfl rfl
private def p57 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5)
private def t58 : Tape V := (.divide 0 2 1,p57)::t57
private theorem ok58 : Checked 2 F t58 78 := by
  apply Checked.push ok57
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t57 0 = some p56 from rfl]
  congr 1
  unfold p56 p57
  ring
private def p58 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 2) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t59 : Tape V := (.input 8,p58)::t58
private theorem ok59 : Checked 2 F t59 79 := by
  apply Checked.push ok58
  exact .input (by rfl)
private def p59 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 2) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4)
private def t60 : Tape V := (.literal 50 (2 : V),p59)::t59
private theorem ok60 : Checked 2 F t60 80 := by
  apply Checked.push ok59
  have h : p59 = p8*X (2:V) := by unfold p59 p8 x; ring
  rw [h]
  apply Valid.literal _ (p := p8) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p8.totalDegree ≤ 1 := by
    unfold p8 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p60 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 4)
private def t61 : Tape V := (.literal 54 (4 : V),p60)::t60
private theorem ok61 : Checked 2 F t61 81 := by
  apply Checked.push ok60
  have h : p60 = p5*X (4:V) := by unfold p60 p5 x; ring
  rw [h]
  apply Valid.literal _ (p := p5) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p5.totalDegree ≤ 1 := by
    unfold p5 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p61 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t62 : Tape V := (.add 2 1,p61)::t61
private theorem ok62 : Checked 2 F t62 82 := by
  apply Checked.push ok61
  have h : p61 = p58 + p59 := by unfold p61 p58 p59; ring
  rw [h]
  exact .add rfl rfl
private def p62 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 2 * x 4)
private def t63 : Tape V := (.add 0 1,p62)::t62
private theorem ok63 : Checked 2 F t63 83 := by
  apply Checked.push ok62
  have h : p62 = p61 + p60 := by unfold p62 p61 p60; ring
  rw [h]
  exact .add rfl rfl
private def p63 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4)
private def t64 : Tape V := (.divide 0 2 1,p63)::t63
private theorem ok64 : Checked 2 F t64 89 := by
  apply Checked.push ok63
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t63 0 = some p62 from rfl]
  congr 1
  unfold p62 p63
  ring
private def p64 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t65 : Tape V := (.input 9,p64)::t64
private theorem ok65 : Checked 2 F t65 90 := by
  apply Checked.push ok64
  exact .input (by rfl)
private def p65 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t66 : Tape V := (.literal 12 (3 : V),p65)::t65
private theorem ok66 : Checked 2 F t66 91 := by
  apply Checked.push ok65
  have h : p65 = p52*X (3:V) := by unfold p65 p52 x; ring
  rw [h]
  apply Valid.literal _ (p := p52) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p52.totalDegree ≤ 1 := by
    unfold p52 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p66 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 5)
private def t67 : Tape V := (.literal 27 (5 : V),p66)::t66
private theorem ok67 : Checked 2 F t67 92 := by
  apply Checked.push ok66
  have h : p66 = p38*X (5:V) := by unfold p66 p38 x; ring
  rw [h]
  apply Valid.literal _ (p := p38) rfl
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have hh : p38.totalDegree ≤ 1 := by
    unfold p38 x
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals apply linearTerm <;> simp
  omega
private def p67 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t68 : Tape V := (.add 2 1,p67)::t67
private theorem ok68 : Checked 2 F t68 93 := by
  apply Checked.push ok67
  have h : p67 = p64 + p65 := by unfold p67 p64 p65; ring
  rw [h]
  exact .add rfl rfl
private def p68 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t69 : Tape V := (.add 0 1,p68)::t68
private theorem ok69 : Checked 2 F t69 94 := by
  apply Checked.push ok68
  have h : p68 = p67 + p66 := by unfold p68 p67 p66; ring
  rw [h]
  exact .add rfl rfl
private def p69 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t70 : Tape V := (.divide 0 2 1,p69)::t69
private theorem ok70 : Checked 2 F t70 100 := by
  apply Checked.push ok69
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t69 0 = some p68 from rfl]
  congr 1
  unfold p68 p69
  ring
private def p70 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t71 : Tape V := (.add 60 50,p70)::t70
private theorem ok71 : Checked 2 F t71 101 := by
  apply Checked.push ok70
  have h : p70 = p9 + p19 := by unfold p70 p9 p19; ring
  rw [h]
  exact .add rfl rfl
private def p71 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 5)
private def t72 : Tape V := (.add 0 49,p71)::t71
private theorem ok72 : Checked 2 F t72 102 := by
  apply Checked.push ok71
  have h : p71 = p70 + p21 := by unfold p71 p70 p21; ring
  rw [h]
  exact .add rfl rfl
private def p72 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t73 : Tape V := (.add 0 48,p72)::t72
private theorem ok73 : Checked 2 F t73 103 := by
  apply Checked.push ok72
  have h : p72 = p71 + p23 := by unfold p72 p71 p23; ring
  rw [h]
  exact .add rfl rfl
private def p73 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 4)
private def t74 : Tape V := (.add 0 47,p73)::t73
private theorem ok74 : Checked 2 F t74 104 := by
  apply Checked.push ok73
  have h : p73 = p72 + p25 := by unfold p73 p72 p25; ring
  rw [h]
  exact .add rfl rfl
private def p74 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 4)
private def t75 : Tape V := (.add 0 46,p74)::t74
private theorem ok75 : Checked 2 F t75 105 := by
  apply Checked.push ok74
  have h : p74 = p73 + p27 := by unfold p74 p73 p27; ring
  rw [h]
  exact .add rfl rfl
private def p75 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t76 : Tape V := (.add 0 45,p75)::t75
private theorem ok76 : Checked 2 F t76 106 := by
  apply Checked.push ok75
  have h : p75 = p74 + p29 := by unfold p75 p74 p29; ring
  rw [h]
  exact .add rfl rfl
private def p76 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t77 : Tape V := (.add 0 62,p76)::t76
private theorem ok77 : Checked 2 F t77 107 := by
  apply Checked.push ok76
  have h : p76 = p75 + p13 := by unfold p76 p75 p13; ring
  rw [h]
  exact .add rfl rfl
private def p77 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t78 : Tape V := (.add 0 62,p77)::t77
private theorem ok78 : Checked 2 F t78 108 := by
  apply Checked.push ok77
  have h : p77 = p76 + p14 := by unfold p77 p76 p14; ring
  rw [h]
  exact .add rfl rfl
private def p78 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t79 : Tape V := (.add 0 62,p78)::t78
private theorem ok79 : Checked 2 F t79 109 := by
  apply Checked.push ok78
  have h : p78 = p77 + p15 := by unfold p78 p77 p15; ring
  rw [h]
  exact .add rfl rfl
private def p79 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t80 : Tape V := (.add 0 62,p79)::t79
private theorem ok80 : Checked 2 F t80 110 := by
  apply Checked.push ok79
  have h : p79 = p78 + p16 := by unfold p79 p78 p16; ring
  rw [h]
  exact .add rfl rfl
private def p80 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((2:ℤ) : CohProof.Poly V) * (x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t81 : Tape V := (.add 0 62,p80)::t80
private theorem ok81 : Checked 2 F t81 111 := by
  apply Checked.push ok80
  have h : p80 = p79 + p17 := by unfold p80 p79 p17; ring
  rw [h]
  exact .add rfl rfl
private def p81 : Poly V := ((1:ℤ) : CohProof.Poly V) * (1) + ((2:ℤ) : CohProof.Poly V) * (x 0) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((2:ℤ) : CohProof.Poly V) * (x 3) + ((-2:ℤ) : CohProof.Poly V) * (x 3 * x 4)
private def t82 : Tape V := (.add 0 62,p81)::t81
private theorem ok82 : Checked 2 F t82 112 := by
  apply Checked.push ok81
  have h : p81 = p80 + p18 := by unfold p81 p80 p18; ring
  rw [h]
  exact .add rfl rfl
private def p82 : Poly V := ((1:ℤ) : CohProof.Poly V) * (x 0) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3 * x 4)
private def t83 : Tape V := (.divide 0 2 1,p82)::t82
private theorem ok83 : Checked 2 F t83 118 := by
  apply Checked.push ok82
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t82 0 = some p81 from rfl]
  congr 1
  unfold p81 p82
  ring
private def p83 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((1:ℤ) : CohProof.Poly V) * (x 4) + ((1:ℤ) : CohProof.Poly V) * (x 5)
private def t84 : Tape V := (.add 75 62,p83)::t83
private theorem ok84 : Checked 2 F t84 119 := by
  apply Checked.push ok83
  have h : p83 = p7 + p20 := by unfold p83 p7 p20; ring
  rw [h]
  exact .add rfl rfl
private def p84 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((1:ℤ) : CohProof.Poly V) * (x 4) + ((1:ℤ) : CohProof.Poly V) * (x 5)
private def t85 : Tape V := (.add 0 61,p84)::t84
private theorem ok85 : Checked 2 F t85 120 := by
  apply Checked.push ok84
  have h : p84 = p83 + p22 := by unfold p84 p83 p22; ring
  rw [h]
  exact .add rfl rfl
private def p85 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((1:ℤ) : CohProof.Poly V) * (x 4)
private def t86 : Tape V := (.add 0 60,p85)::t85
private theorem ok86 : Checked 2 F t86 121 := by
  apply Checked.push ok85
  have h : p85 = p84 + p24 := by unfold p85 p84 p24; ring
  rw [h]
  exact .add rfl rfl
private def p86 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((1:ℤ) : CohProof.Poly V) * (x 4)
private def t87 : Tape V := (.add 0 59,p86)::t86
private theorem ok87 : Checked 2 F t87 122 := by
  apply Checked.push ok86
  have h : p86 = p85 + p26 := by unfold p86 p85 p26; ring
  rw [h]
  exact .add rfl rfl
private def p87 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 4)
private def t88 : Tape V := (.add 0 58,p87)::t87
private theorem ok88 : Checked 2 F t88 123 := by
  apply Checked.push ok87
  have h : p87 = p86 + p28 := by unfold p87 p86 p28; ring
  rw [h]
  exact .add rfl rfl
private def p88 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 2) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 3) + ((2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t89 : Tape V := (.add 0 57,p88)::t88
private theorem ok89 : Checked 2 F t89 124 := by
  apply Checked.push ok88
  have h : p88 = p87 + p30 := by unfold p88 p87 p30; ring
  rw [h]
  exact .add rfl rfl
private def p89 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 3) + ((2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t90 : Tape V := (.add 0 52,p89)::t89
private theorem ok90 : Checked 2 F t90 125 := by
  apply Checked.push ok89
  have h : p89 = p88 + p36 := by unfold p89 p88 p36; ring
  rw [h]
  exact .add rfl rfl
private def p90 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 4) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 3) + ((2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t91 : Tape V := (.add 0 45,p90)::t90
private theorem ok91 : Checked 2 F t91 126 := by
  apply Checked.push ok90
  have h : p90 = p89 + p44 := by unfold p90 p89 p44; ring
  rw [h]
  exact .add rfl rfl
private def p91 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 1 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 3) + ((2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t92 : Tape V := (.add 0 40,p91)::t91
private theorem ok92 : Checked 2 F t92 127 := by
  apply Checked.push ok91
  have h : p91 = p90 + p50 := by unfold p91 p90 p50; ring
  rw [h]
  exact .add rfl rfl
private def p92 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((1:ℤ) : CohProof.Poly V) * (x 2 * x 4) + ((-2:ℤ) : CohProof.Poly V) * (x 3) + ((2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t93 : Tape V := (.add 0 34,p92)::t92
private theorem ok93 : Checked 2 F t93 128 := by
  apply Checked.push ok92
  have h : p92 = p91 + p57 := by unfold p92 p91 p57; ring
  rw [h]
  exact .add rfl rfl
private def p93 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-2:ℤ) : CohProof.Poly V) * (x 3) + ((2:ℤ) : CohProof.Poly V) * (x 3 * x 4) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 5)
private def t94 : Tape V := (.add 0 29,p93)::t93
private theorem ok94 : Checked 2 F t94 129 := by
  apply Checked.push ok93
  have h : p93 = p92 + p63 := by unfold p93 p92 p63; ring
  rw [h]
  exact .add rfl rfl
private def p94 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-2:ℤ) : CohProof.Poly V) * (x 0) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((2:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-2:ℤ) : CohProof.Poly V) * (x 3) + ((2:ℤ) : CohProof.Poly V) * (x 3 * x 4)
private def t95 : Tape V := (.add 0 24,p94)::t94
private theorem ok95 : Checked 2 F t95 130 := by
  apply Checked.push ok94
  have h : p94 = p93 + p69 := by unfold p94 p93 p69; ring
  rw [h]
  exact .add rfl rfl
private def p95 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1) + ((-1:ℤ) : CohProof.Poly V) * (x 0) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 3) + ((1:ℤ) : CohProof.Poly V) * (x 0 * x 5) + ((-1:ℤ) : CohProof.Poly V) * (x 3) + ((1:ℤ) : CohProof.Poly V) * (x 3 * x 4)
private def t96 : Tape V := (.divide 0 2 1,p95)::t95
private theorem ok96 : Checked 2 F t96 136 := by
  apply Checked.push ok95
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t95 0 = some p94 from rfl]
  congr 1
  unfold p94 p95
  ring
private def p96 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1)
private def t97 : Tape V := (.add 13 0,p96)::t96
private theorem ok97 : Checked 2 F t97 137 := by
  apply Checked.push ok96
  have h : p96 = p82 + p95 := by unfold p96 p82 p95; ring
  rw [h]
  exact .add rfl rfl
private def p97 : Poly V := ((-1:ℤ) : CohProof.Poly V) * (1)
private def t98 : Tape V := (.divide 0 2 1,p97)::t97
private theorem ok98 : Checked 2 F t98 143 := by
  apply Checked.push ok97
  apply Valid.divide 2 1 (by decide)
  rw [show lineAt t97 0 = some p96 from rfl]
  congr 1
  unfold p96 p97
  ring
def triangleTape : Tape V := t98
theorem replay : Checked 2 trianglePremises triangleTape 143 ∧ triangleTape.length = 98 ∧ lineAt triangleTape 0 = some (-1) := by
  refine ⟨ok98,rfl,?_⟩
  change lineAt t98 0 = _
  rw [show lineAt t98 0 = some p97 from rfl]
  congr 1
  unfold p97
  ring
#print axioms replay
end CohProof.TriangleReplay
