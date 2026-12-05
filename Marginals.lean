import LocalCNF
noncomputable section
open Question13.Coh MvPolynomial
open scoped BigOperators
namespace CohProof
variable {X A : Type} [DecidableEq X] {U : Finset X} {x : X}

def splitAssign (hx : x ∉ U) : Assignment A (insert x U) ≃ Assignment A U × A where
  toFun f := (fun i => f ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
    f ⟨x, Finset.mem_insert_self ..⟩)
  invFun z i := if h : i.val = x then z.2 else z.1 ⟨i.val,Finset.mem_of_mem_insert_of_ne i.property h⟩
  left_inv f := by funext i; dsimp only; split <;> congr 1 <;> apply Subtype.ext <;> grind
  right_inv := by
    rintro ⟨f,a⟩; apply Prod.ext
    · funext i; simp [show i.val ≠ x from fun e => hx (e ▸ i.property)]
    · simp

theorem mon_insert (hx : x ∉ U) (f : Assignment A (insert x U)) :
    mon f = bit x ((splitAssign hx f).2) * mon (splitAssign hx f).1 := by
  let e := (Finset.subtypeInsertEquivOption hx).symm
  have eq := e.prod_comp (fun i => bit i.val (f i))
  rw [Fintype.prod_option] at eq
  exact eq.symm

variable [Fintype A] {P : Instance X (fun _ => A)} {G : Set (Poly (X×A))} {k : ℕ}
def blockCount (q k : ℕ) := (q+1)^k
theorem assignmentCount (U : Finset X) (h : U.card ≤ k) :
    Fintype.card (Assignment A U) ≤ blockCount (Fintype.card A) k := by
  change Fintype.card (U → A) ≤ _
  rw [Fintype.card_fun, Fintype.card_coe]
  dsimp [blockCount]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) h)

/-- One-step marginalization, multiplying a singleton one-hot equation by
exactly the variables in the parent monomial. -/
theorem coverEq (input : ∀ p, Direct P p → p ∈ G) (hx : x ∉ U)
    (t : Assignment A U) (hk : U.card < k) :
    EqCP k G (oneCost (Fintype.card A)+k) (mon t -
      ∑ a : A, mon ((splitAssign hx).symm (t,a))) := by
  have h := oneHot (k := k) input x
  have deg : ((∑ a : A, bit x a)-1).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (by simp [bit]))) (by simp))
  have lift := liftEqCP (Finset.univ : Finset U) (fun i => (i.val,t i)) h
    (by simp only [Finset.card_univ,Fintype.card_coe]; omega)
  have v (a : A) : mon ((splitAssign hx).symm (t,a)) = bit x a * mon t := by
    rw [mon_insert hx, Equiv.apply_symm_apply]
  simp_rw [v]
  rw [← Finset.sum_mul]
  apply EqCP.budget (by convert lift.symm using 1; change _ = -(_ * mon t); ring)
  simp; omega

def localCost (q k : ℕ) := illegalCost k + 10 + (k+2)*
  (4+blockCount q k*(oneCost q+k+1)) + oneCost q

theorem simplexCP (input : ∀ p, Direct P p → p ∈ G) (U : Finset X) (hk : U.card ≤ k) :
    EqCP k G (localCost (Fintype.card A) k) (1-∑ t : Assignment A U, mon t) := by
  classical
  let q := Fintype.card A
  let C := 4 + blockCount q k*(oneCost q+k+1)
  suffices bounded : ∀ (W : Finset X), W.card ≤ k →
      EqCP k G (1+W.card*C) (1-∑ t : Assignment A W, mon t) by
    apply (bounded U hk).budget
    dsimp [localCost,C,q]
    nlinarith [Nat.mul_le_mul_right (4+blockCount (Fintype.card A) k*
      (oneCost (Fintype.card A)+k+1)) hk]
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _
    have emp : (1-∑ t : Assignment A (∅ : Finset X), mon t : Poly (X×A)) = 0 := by
      simp [mon, Assignment]
    rw [emp]
    simp only [Finset.card_empty, zero_mul, add_zero, EqCP, neg_zero, CP.zero, and_self]
  | insert x W hx ih =>
    intro size
    rw [Finset.card_insert_of_notMem hx] at size ⊢
    have eq := eqSumCP (Finset.univ : Finset (Assignment A W)) _
      (fun t _ => coverEq input hx t (by omega : W.card < k))
    have prev := ih (by omega)
    have tot := prev.add eq
    have split : (∑ f : Assignment A (insert x W), mon f) =
        ∑ t : Assignment A W, ∑ a : A, mon ((splitAssign hx).symm (t,a)) := by
      simpa only [Fintype.sum_prod_type] using ((splitAssign (A := A) hx).symm.sum_comp mon).symm
    apply EqCP.budget (by
      convert tot using 1
      rw [Finset.sum_sub_distrib, split]
      ring)
    simp only [Finset.card_univ]
    have cc := assignmentCount (A := A) W (by omega : W.card ≤ k)
    dsimp [C,q]
    nlinarith [Nat.mul_le_mul_right (oneCost (Fintype.card A)+k+1) cc]
end CohProof
