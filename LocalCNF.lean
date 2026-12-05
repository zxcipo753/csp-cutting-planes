import CuttingPlanes
import PinCut
noncomputable section
open MvPolynomial Question13.Coh
open scoped BigOperators
namespace CohProof
variable {X A : Type} [Fintype A] [DecidableEq X]
abbrev Assignment (A : Type) {X : Type} (U : Finset X) := U → A
def bit (x : X) (a : A) : Poly (X × A) := MvPolynomial.X (x,a)
def mon {U : Finset X} (t : Assignment A U) : Poly (X × A) := ∏ i : U, bit i.val (t i)

/-- Boolean bounds and the inequalities of the direct one-hot clauses.
A constraint on repeated positions has one literal per distinct variable. -/
inductive Direct (P : Instance X (fun _ => A)) : Poly (X × A) → Prop where
  | low (x a) : Direct P (bit x a)
  | high (x a) : Direct P (1-bit x a)
  | alo (x) : Direct P ((∑ a : A, bit x a)-1)
  | amo (x) (a b : A) : a ≠ b → Direct P (1-bit x a-bit x b)
  | forbid (c : P.C) (t : Assignment A (P.scope c)) : t ∉ P.rel c →
      Direct P (((P.scope c).card : Poly (X × A))-1-∑ i : P.scope c, bit i.val (t i))

variable {P : Instance X (fun _ => A)} {G : Set (Poly (X×A))} {k : ℕ}
def oneCost (q : ℕ) := 30*(q+2)^2
theorem oneHot (input : ∀ p, Direct P p → p ∈ G) (v : X) :
    EqCP k G (oneCost (Fintype.card A)) ((∑ a : A, bit v a)-1) := by
  classical
  let q := Fintype.card A
  have part (S : Finset A) : CP k G (1+S.card*(12*q+15)) (1-∑ a ∈ S, bit v a) := by
    induction S using Finset.induction_on with
    | empty => simpa using (CP.one (V := X×A) (k := k) (G := G))
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      by_cases e : S.card = 0
      · have es := Finset.card_eq_zero.mp e
        subst S
        simp only [Finset.sum_empty, add_zero]
        exact (CP.given (input _ (.high v a))).budget (by omega)
      have pos : 0 < S.card := by omega
      have addPair := sumCP S (fun b => 1-bit v b-bit v a)
        (fun b hb => CP.given (k := k) (input _ (.amo v b a (by rintro rfl; exact ha hb))))
      have forms : (∑ b ∈ S, (1-bit v b-bit v a)) =
          (S.card : Poly (X×A)) - (∑ b ∈ S, bit v b) - (S.card : Poly (X×A))*bit v a := by
        simp [Finset.sum_sub_distrib, nsmul_eq_mul]
      rw [forms] at addPair
      have res := CP.round (p := 1-(bit v a+∑ b ∈ S, bit v b)) S.card (S.card-1) (by omega) (by
        convert CP.add (CP.scale (S.card-1) ih) addPair using 1
        rw [Nat.cast_sub pos]; push_cast; ring)
      apply res.budget
      have sq : S.card ≤ q := Finset.card_le_univ _
      have e1 := Nat.log2_le_self (S.card-1)
      have e2 := Nat.log2_le_self S.card
      have es : S.card-1 ≤ S.card := Nat.sub_le .. 
      simp only [Nat.add_mul, Nat.one_mul] 
      omega
  refine ⟨(CP.given (input _ (.alo v))).budget (by exact Nat.succ_le_of_lt (by dsimp [oneCost]; positivity)), ?_⟩
  rw [neg_sub]
  apply (part Finset.univ).budget
  simp only [Finset.card_univ]
  dsimp [oneCost,q]; nlinarith

theorem prodDeg {I V : Type} (S : Finset I) (v : I → V) :
    (∏ i ∈ S, (MvPolynomial.X (v i) : Poly V)).totalDegree ≤ S.card := by
  simpa using MvPolynomial.totalDegree_finsetProd (R := ℤ) S (fun i => MvPolynomial.X (v i))

theorem productUpper {I V : Type} {F : Set (Poly V)} (S : Finset I) (v : I → V)
    (hi : ∀ i ∈ S, CP k F 1 (1-MvPolynomial.X (v i)))
    (size : S.card ≤ k) :
    CP k F (1+S.card*(k+4)) (1-∏ i ∈ S, MvPolynomial.X (v i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (CP.zero (V := V) (k := k) (G := F))
  | insert i S h ih =>
    rw [Finset.card_insert_of_notMem h] at size ⊢
    rw [Finset.prod_insert h]
    have base := ih (fun j hj => hi j (by simp [hj])) (by omega)
    have deg : (1-(MvPolynomial.X (v i) : Poly V)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    have step := liftCP S v (hi i (by simp)) (by omega)
    apply CP.budget (by convert CP.add base step using 1; ring)
    simp [Nat.add_mul]; omega

theorem monBounds (input : ∀ p, Direct P p → p ∈ G) {U : Finset X}
    (t : Assignment A U) (h : U.card ≤ k) :
    CP k G (k+2) (mon t) ∧ CP k G (1+k*(k+4)) (1-mon t) := by
  classical
  have one := liftCP (Finset.univ : Finset U) (fun i => (i.val,t i))
    (CP.one (G := G) (k := k)) (by simpa using h)
  refine ⟨(by simpa [mon,bit] using one : CP k G (1+U.card) (mon t)) |>.budget (by omega), ?_⟩
  have hu := productUpper (Finset.univ : Finset U) (fun i => (i.val,t i)) (k := k)
    (fun i _ => CP.given (input _ (.high i.val (t i)))) (by simpa using h)
  apply (by simpa [mon,bit] using hu : CP k G (1+U.card*(k+4)) (1-mon t)) |>.budget
  gcongr

theorem belowBit (input : ∀ p, Direct P p → p ∈ G) {U : Finset X}
    (t : Assignment A U) (h : U.card ≤ k) (i : U) :
    CP k G (3+k*(k+4)) (bit i.val (t i)-mon t) := by
  classical
  let S := Finset.univ.erase i
  let v (j : U) := (j.val,t j)
  have si : S.card+1 = U.card := by
    simpa [S] using Finset.card_erase_add_one (Finset.mem_univ i)
  have hu := productUpper S v (k := k)
    (fun j _ => CP.given (input _ (.high j.val (t j)))) (by omega)
  have deg := (MvPolynomial.totalDegree_sub (1:Poly (X×A)) (∏ j ∈ S, MvPolynomial.X (v j))).trans
    (max_le (by simp) (prodDeg S v))
  have lift := CP.literal (v i) ((MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_X]; omega)) hu
  have prod : mon t = (∏ j ∈ S, MvPolynomial.X (v j))*MvPolynomial.X (v i) :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [prod]
  apply CP.budget (by convert lift using 1; dsimp [v,bit]; ring)
  nlinarith [Nat.mul_le_mul_right (k+4) (by omega : S.card ≤ k)]

def illegalCost (k : ℕ) := 40*(k+3)^4
theorem illegalCP (input : ∀ p, Direct P p → p ∈ G) {U : Finset X}
    (t : Assignment A U) (h : U.card ≤ k) (bad : ¬P.Legal t) :
    CP k G (illegalCost k) (-mon t) := by
  classical
  obtain ⟨c,hc,ban⟩ := not_forall.mp bad |>.imp (fun c hc => by simpa using hc)
  let W := P.scope c
  let tc : Assignment A W := fun i => t ⟨i.val,hc i.property⟩
  have bt : tc ∉ P.rel c := ban
  have f := CP.given (k := k) (input _ (Direct.forbid (P := P) c tc bt))
  have wk : W.card ≤ k := (Finset.card_le_card hc).trans h
  by_cases e : W.card = 0
  · have emp : IsEmpty W := (Fintype.card_eq_zero_iff.mp (by simpa using e))
    change CP _ _ _ ((W.card:Poly (X×A))-1-∑ i : W, bit i.val (tc i)) at f
    simp [e] at f
    have high := (monBounds input t h).2
    apply CP.budget (by convert CP.add f high using 1; ring)
    dsimp [illegalCost]; nlinarith [Nat.zero_le (k^4),Nat.zero_le (k^3)]
  · have sumB := sumCP (Finset.univ : Finset W) (fun i => bit i.val (tc i)-mon t)
      (fun i _ => belowBit input t h ⟨i.val,hc i.property⟩)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul] at sumB
    have cut := CP.round (p := -mon t) W.card (W.card-1) (by omega) (by
      convert CP.add f sumB using 1
      change (W.card:Poly (X×A)) * -mon t + _ = ((W.card:Poly (X×A))-1-_) + _
      rw [Nat.cast_sub (by omega : 1 ≤ W.card)]; push_cast; ring)
    apply cut.budget
    dsimp [illegalCost]
    have := Nat.log2_le_self W.card
    nlinarith [Nat.mul_le_mul_right (3+k*(k+4)+1) wk, Nat.zero_le (k^4),Nat.zero_le (k^3)]
end CohProof
