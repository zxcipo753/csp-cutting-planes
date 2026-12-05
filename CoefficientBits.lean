import Trace
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace CohProof
variable {V : Type}
def Height (p : Poly V) (B : ℕ) := ∀ m, (p.coeff m).natAbs ≤ B

theorem Height.mono {p : Poly V} {a b : ℕ} (h : Height p a) (e : a ≤ b) : Height p b := fun m => (h m).trans e
theorem height_add {p q : Poly V} {a b} (h : Height p a) (j : Height q b) : Height (p+q) (a+b) := by
  intro m; rw [MvPolynomial.coeff_add]; exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h m) (j m))
theorem height_sub {p q : Poly V} {a b} (h : Height p a) (j : Height q b) : Height (p-q) (a+b) := by
  rw [sub_eq_add_neg]; apply height_add h; intro m; simpa using j m
theorem height_nat (n : ℕ) : Height (n : Poly V) n := by
  classical
  intro m
  rw [show (n : Poly V) = MvPolynomial.C (n:ℤ) by simp, MvPolynomial.coeff_C]
  split_ifs <;> simp
theorem height_X (v : V) : Height (X v) 1 := by
  classical
  intro m; rw [MvPolynomial.coeff_X]; split_ifs <;> decide
theorem height_sum {J : Type} (s : Finset J) (p : J → Poly V) (h : ∀ j ∈ s, Height (p j) B) :
    Height (∑ j ∈ s, p j) (s.card * B) := by
  intro m; rw [MvPolynomial.coeff_sum]
  apply (Int.natAbs_sum_le _ _).trans
  simpa using Finset.sum_le_sum (fun j hj => h j hj m)

theorem direct_metrics {X A : Type} [Fintype A] {P : Question13.Coh.Instance X (fun _ => A)}
    (ar : P.Arity k) {p : Poly (X×A)} (h : Direct P p) :
    p.totalDegree ≤ 1 ∧ Height p (2*k+Fintype.card A+5) := by
  classical
  have hd {J : Type} [Fintype J] (l : J → X×A) :
      (∑ j, (MvPolynomial.X (l j) : Poly (X×A))).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (by simp))
  have ho : Height (1 : Poly (X×A)) 1 := by simpa using (height_nat (V := X×A) 1)
  cases h with
  | low v a => exact ⟨by simp [bit],(height_X _).mono (by omega)⟩
  | high v a =>
    exact ⟨(totalDegree_sub _ _).trans (by simp [bit]), (height_sub ho (height_X _)).mono (by omega)⟩
  | alo v =>
    refine ⟨(totalDegree_sub _ _).trans (max_le (hd _) (by simp)),?_⟩
    apply (height_sub (height_sum Finset.univ _ (fun a _ => height_X (v,a))) ho).mono
    simp; omega
  | amo x a b _ =>
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (by simp [bit])) (by simp [bit])),?_⟩
    exact (height_sub (height_sub ho (height_X _)) (height_X _)).mono (by omega)
  | forbid c t ban =>
    have dnat (n : ℕ) : (n : Poly (X×A)).totalDegree = 0 := by
      rw [show (n : Poly (X×A)) = MvPolynomial.C (n:ℤ) by simp]; exact totalDegree_C _
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (by simp [dnat])) (hd _)),?_⟩
    apply (height_sub (height_sub (height_nat _) ho)
      (height_sum Finset.univ _ (fun i _ => height_X (i.val,t i)))).mono
    simp; have := ar c; omega

private theorem coefficient_scaled (d : ℕ) (p : Poly V) (m) :
    ((d : Poly V)*p).coeff m = (d:ℤ)*p.coeff m := by
  rw [show (d : Poly V) = MvPolynomial.C (d:ℤ) by simp, coeff_C_mul]

private theorem degree_divide {d r : ℕ} {p : Poly V} (h : r < d) :
    p.totalDegree ≤ ((d:Poly V)*p+r).totalDegree := by
  classical
  apply Finset.sup_le
  intro m hm
  by_cases z : m = 0
  · subst m; simp
  · apply MvPolynomial.le_totalDegree
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_add,coefficient_scaled, show (r:Poly V) = MvPolynomial.C (r:ℤ) by simp,
      coeff_C_of_ne_zero z,add_zero]
    exact mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) hm

private theorem Valid.metrics {k F T i p B : _} (v : Valid (V := V) k F T i p)
    (input : ∀ p ∈ F, p.totalDegree ≤ k ∧ Height p (2^B))
    (old : ∀ p ∈ T.map Prod.snd, p.totalDegree ≤ k ∧ Height p (2^B)) :
    p.totalDegree ≤ k ∧ Height p (2^(B+i.charge)) := by
  classical
  have grow (n : ℕ) : 2^B ≤ 2^(B+n) := Nat.pow_le_pow_right (by decide) (by omega)
  have get {p i} (h : lineAt T i = some p) := old p (lookup_mem.mpr ⟨i,h⟩)
  cases v with
  | input hi =>
    obtain ⟨a,b⟩ := input _ (List.mem_iff_getElem?.mpr ⟨_,hi⟩)
    exact ⟨a,b.mono (grow _)⟩
  | zero => exact ⟨by simp,fun m => by simp⟩
  | one => exact ⟨by simp,(by simpa using height_nat (V := V) 1 : Height 1 1).mono (Nat.one_le_two_pow)⟩
  | add h1 h2 =>
    obtain ⟨a,b⟩ := get h1
    obtain ⟨c,d⟩ := get h2
    exact ⟨(totalDegree_add _ _).trans (max_le a c),(height_add b d).mono (by dsimp [Instruction.charge]; rw [pow_succ]; omega)⟩
  | scale d h =>
    obtain ⟨deg,b⟩ := get h
    refine ⟨(totalDegree_mul _ _).trans ?_,fun m => ?_⟩
    · rw [show (d:Poly V) = MvPolynomial.C (d:ℤ) by simp, totalDegree_C,zero_add]; exact deg
    · rw [coefficient_scaled,Int.natAbs_mul]
      change d * _ ≤ 2^(B+(d.log2+2))
      rw [pow_add, mul_comm d]
      exact Nat.mul_le_mul (b m) (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  | @divide i p d r h hit =>
    obtain ⟨deg,b⟩ := get hit
    refine ⟨(degree_divide h).trans deg,fun m => ?_⟩
    have e := b m
    rw [MvPolynomial.coeff_add,coefficient_scaled] at e
    let t := (r : Poly V).coeff m
    let z := p.coeff m
    have rr : t.natAbs ≤ r := height_nat _ _
    have tri := Int.natAbs_add_le ((d:ℤ)*z+t) (-t)
    simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at tri
    have pos : 1 ≤ d := by omega
    have l : z.natAbs ≤ d*z.natAbs := by simpa using Nat.mul_le_mul_right z.natAbs pos
    have sm : z.natAbs ≤ 2^B + r := by
      change ((d:ℤ)*z+t).natAbs ≤ 2^B at e
      omega
    apply sm.trans
    change 2^B+r ≤ 2^(B+2*(d.log2+2))
    let M := 2^(d.log2+1)
    have rM : r ≤ M := h.le.trans Nat.lt_log2_self.le
    have pB := Nat.two_pow_pos B
    have pM : 0 < M := Nat.two_pow_pos _
    have ee : 2^(B+(d.log2+1)+1) ≤ 2^(B+2*(d.log2+2)) := Nat.pow_le_pow_right (by decide) (by omega)
    apply le_trans _ ee; rw [pow_succ,pow_add]
    change 2^B+r ≤ 2^B*M*2
    nlinarith [Nat.mul_le_mul_left (2^B) (show 1 ≤ M by omega),
      Nat.mul_le_mul_right M (show 1 ≤ 2^B by omega)]
  | literal v h deg =>
    refine ⟨deg,fun m => ?_⟩
    rw [coeff_mul_X']; split_ifs
    · exact ((get h).2 _).trans (grow _)
    · simp

theorem Checked.metrics {k F T b B : _} (ok : Checked (V := V) k F T b)
    (axioms : ∀ p ∈ F, p.totalDegree ≤ k ∧ Height p (2^B)) :
    ∀ p ∈ T.map Prod.snd, p.totalDegree ≤ k ∧ Height p (2^(B+b)) := by
  induction ok with
  | nil => simp
  | @push T b i p old v ih =>
    intro z hz
    obtain h | hz := List.mem_cons.mp hz
    · subst z
      obtain ⟨a,c⟩ := v.metrics (B := B+b) (fun p hp =>
        ⟨(axioms p hp).1,(axioms p hp).2.mono (Nat.pow_le_pow_right (by decide) (by omega))⟩) ih
      exact ⟨a,c.mono (by rw [Nat.add_assoc])⟩
    · exact ⟨(ih z hz).1,(ih z hz).2.mono (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem support_count [Fintype V] (p : Poly V) (deg : p.totalDegree ≤ k) :
    p.support.card ≤ (Fintype.card V+1)^k := by
  classical
  let l (e : p.support) := e.val.toMultiset.toList
  have short (e : p.support) : (l e).length ≤ k := by
    rw [Multiset.length_toList,Finsupp.card_toMultiset]
    exact (MvPolynomial.le_totalDegree e.property).trans deg
  let enc (e : p.support) (i : Fin k) := (l e)[i.val]?
  have inj : Function.Injective enc := by
    intro s t h
    have eq : l s = l t := List.ext_getElem? (fun i => by
      by_cases hi : i < k
      · exact congrFun h ⟨i,hi⟩
      · rw [List.getElem?_eq_none (by have := short s; omega),
          List.getElem?_eq_none (by have := short t; omega)])
    have ms := congrArg (fun z : List V => (z : Multiset V)) eq
    simp only [l,Multiset.coe_toList] at ms
    apply Subtype.ext
    ext v
    simpa using congrArg (fun z : Multiset V => z.count v) ms
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc inj
end CohProof
