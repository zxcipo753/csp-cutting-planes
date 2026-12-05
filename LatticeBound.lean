import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Polynomial-bit separation for infeasible integer linear systems. -/
noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace CohProof
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def ratMat (A : Matrix ι κ ℤ) : Matrix ι κ ℚ := A.map fun x => (x : ℚ)
def ratVec (b : ι → ℤ) : ι → ℚ := fun i => (b i : ℚ)

omit [Fintype ι] in
@[simp] theorem ratVec_mul (A : Matrix ι κ ℤ) (z : κ → ℤ) :
    ratVec (A *ᵥ z) = ratMat A *ᵥ ratVec z := by
  ext i; simp [ratVec, ratMat, Matrix.mulVec, dotProduct]

theorem det_bound [DecidableEq ι] (G : Matrix ι ι ℤ) (K : ℕ)
    (small : ∀ i j, (G i j).natAbs ≤ K) :
    G.det.natAbs ≤ (Fintype.card ι).factorial * K ^ Fintype.card ι := by
  classical
  rw [Matrix.det_apply]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, K ^ Fintype.card ι := by
      apply Finset.sum_le_sum
      intro σ _
      have prodBound : (∏ i, G (σ i) i).natAbs ≤ K ^ Fintype.card ι := by
        change Int.natAbsHom (∏ i, G (σ i) i) ≤ _
        rw [map_prod]
        simpa using (Finset.prod_le_prod (s := Finset.univ)
          (g := fun _ : ι => K) (fun i _ => small (σ i) i))
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;>
        simpa [Units.smul_def] using prodBound
    _ = _ := by simp [Fintype.card_perm]

/-- A consistent rational system with unit-bounded integer matrix has a
common denominator containing polynomially many bits, independently of its RHS. -/
theorem small_denominator (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (unit : ∀ i j, (A i j).natAbs ≤ 1) (x : κ → ℚ)
    (sol : ratMat A *ᵥ x = ratVec b) :
    ∃ (D : ℕ) (z : κ → ℤ), 0 < D ∧ D ≤ 2 ^ ((Fintype.card ι + Fintype.card κ + 2)^2) ∧
      A *ᵥ z = (D : ℤ) • b := by
  classical
  obtain ⟨r, a, inj, sp, li⟩ := exists_linearIndependent' ℚ (ratMat A).row
  let : Finite r := Finite.of_injective a inj
  let : Fintype r := Fintype.ofFinite _
  let C : Matrix r κ ℤ := fun i j => A (a i) j
  let T := ratMat C
  let G := C * Cᵀ
  have liT : LinearIndependent ℚ T.row := li
  have kerT : LinearMap.ker Tᵀ.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    apply Matrix.mulVec_injective_iff.mpr
    simpa using liT
  have kerG : LinearMap.ker (T * Tᵀ).mulVecLin = ⊥ := by
    simpa using (Matrix.ker_mulVecLin_transpose_mul_self Tᵀ).trans kerT
  have gram : ratMat G = T * Tᵀ := by ext i j; simp [ratMat,G,T,Matrix.mul_apply]
  have nz : G.det ≠ 0 := by
    have hh := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp kerG :
        Function.Injective (T * Tᵀ).mulVec)
    have hdet := ((T * Tᵀ).isUnit_iff_isUnit_det.mp hh).ne_zero
    rw [← gram, ratMat, ← Int.cast_det] at hdet
    exact fun eq => hdet (by simp [eq])
  let u := G.cramer (b ∘ a)
  let z := Cᵀ *ᵥ u
  have sel : C *ᵥ z = G.det • (b ∘ a) := by
    simpa only [z, Matrix.mulVec_mulVec] using G.mulVec_cramer (b ∘ a)
  have onR (i : r) : T.row i ⬝ᵥ ratVec z = T.row i ⬝ᵥ ((G.det : ℚ) • x) := by
    have h := congrFun (congrArg ratVec sel) i
    rw [ratVec_mul] at h
    have e := congrFun sol (a i)
    change T.row i ⬝ᵥ x = (b (a i) : ℚ) at e
    rw [dotProduct_smul, e]
    simpa [T, ratVec, Function.comp_def, smul_eq_mul, Matrix.mulVec, Matrix.row] using h
  have allR (i : ι) : (ratMat A).row i ⬝ᵥ ratVec z =
      (ratMat A).row i ⬝ᵥ ((G.det : ℚ) • x) := by
    have mem : (ratMat A).row i ∈ Submodule.span ℚ (Set.range (ratMat A).row) := Submodule.subset_span (R := ℚ) (Set.mem_range_self (f := (ratMat A).row) i)
    rw [← sp, Submodule.mem_span_range_iff_exists_fun] at mem
    obtain ⟨c,hc⟩ := mem
    rw [← hc, sum_dotProduct, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro h _
    simp only [smul_dotProduct]
    change c h • (T.row h ⬝ᵥ ratVec z) = c h • (T.row h ⬝ᵥ ((G.det : ℚ) • x))
    rw [onR]
  have az : A *ᵥ z = G.det • b := by
    ext i
    have h := allR i
    rw [dotProduct_smul] at h
    change (ratMat A *ᵥ ratVec z) i = (G.det : ℚ) * (ratMat A *ᵥ x) i at h
    rw [← ratVec_mul, sol] at h
    change ((A *ᵥ z) i : ℚ) = (G.det : ℚ) * (b i : ℚ) at h
    exact_mod_cast h
  have gb (i j : r) : (G i j).natAbs ≤ Fintype.card κ := by
    change (∑ l, A (a i) l * A (a j) l).natAbs ≤ _
    apply (Int.natAbs_sum_le _ _).trans
    simpa [Int.natAbs_mul] using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : κ => (1 : ℕ))
      (fun l _ => by simpa [Int.natAbs_mul] using Nat.mul_le_mul (unit (a i) l) (unit (a j) l)))
  have cr := Fintype.card_le_of_injective a inj
  let N := Fintype.card ι + Fintype.card κ + 2
  have cr' : Fintype.card r ≤ 2^N := le_trans (by dsimp [N]; omega : Fintype.card r ≤ N) N.lt_two_pow_self.le
  have ck' : Fintype.card κ ≤ 2^N := le_trans (by dsimp [N]; omega : Fintype.card κ ≤ N) N.lt_two_pow_self.le
  have bound1 := det_bound G _ gb
  have bound2 : G.det.natAbs ≤ 2^(N*Fintype.card r + N*Fintype.card r) := by
    rw [pow_add, pow_mul]
    exact bound1.trans (Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left cr' _))
        (Nat.pow_le_pow_left ck' _))
  -- Use the sum of the two dimension contributions, twice, to cover both factors.
  have finalBound : G.det.natAbs ≤ 2 ^ (N^2) := by
    have nr : Fintype.card r ≤ Fintype.card κ := by
      simpa using liT.fintype_card_le_finrank
    apply bound2.trans (Nat.pow_le_pow_right (by decide) ?_)
    have h : 2*Fintype.card r ≤ N := by dsimp [N]; omega
    nlinarith [Nat.mul_le_mul_left N h]
  refine ⟨G.det.natAbs, if 0 ≤ G.det then z else -z, Int.natAbs_pos.mpr nz, finalBound, ?_⟩
  split_ifs with h
  · simpa [Int.natCast_natAbs, abs_of_nonneg h] using az
  · rw [Matrix.mulVec_neg, az, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h), neg_smul]

end CohProof
