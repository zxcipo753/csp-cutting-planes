import CuttingPlanes
import Mathlib.Data.Nat.Log
import LatticeCert
noncomputable section
open MvPolynomial Matrix
open scoped BigOperators
namespace CohProof
variable {V J : Type} [Fintype J] {k n : ℕ} {G : Set (Poly V)}

theorem logMono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_monotone (b := 2) h)
def cutBudget (n t b : ℕ) := 40*(t+2)*(n+b+6)

/-- The point-mass RHS is nonzero only at `s`. No pin equation is a premise
of this CP derivation. -/
theorem pinCut {d : ℕ} (μ : J → ℕ) (s : J) (P H : Poly V) (y : J → Poly V)
    (pos : 0 < μ s) (red : ∀ j, μ j < d)
    (identity : (d : Poly V)*P = H + ∑ j, (μ j : Poly V)*y j)
    (eqH : EqCP k G n H) (nonneg : ∀ j, CP k G n (y j))
    (upper : CP k G n (1-y s)) (simplex : CP k G n (1-∑ j, y j)) :
    CP k G (cutBudget n (Fintype.card J) d.log2) (-(y s)) := by
  classical
  let S := Finset.univ.erase s
  let z : Poly V := ∑ j ∈ S, y j
  let a : Poly V := ∑ j ∈ S, (μ j : Poly V)*y j
  have splitY : (∑ j, y j) = z+y s := (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have splitA : (∑ j, (μ j : Poly V)*y j) = a+(μ s : Poly V)*y s :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have hId := identity
  rw [splitA] at hId
  let N := n+d.log2+2
  have scaled {u : Poly V} (h : CP k G n u) (e : ℕ) (he : e ≤ d) :
      CP k G N ((e : Poly V)*u) := (CP.scale e h).budget (by
        dsimp [N]; have := logMono he; omega)
  have ha := sumCP S (fun j => (μ j : Poly V)*y j)
    (fun j _ => scaled (nonneg j) (μ j) (red j).le)
  have hb := sumCP S (fun j => ((d-μ j : ℕ) : Poly V)*y j)
    (fun j _ => scaled (nonneg j) (d-μ j) (Nat.sub_le ..))
  have bform : (∑ j ∈ S, ((d-μ j : ℕ) : Poly V)*y j) = (d:Poly V)*z-a := by
    simp only [Nat.cast_sub (red _).le, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, a, z]
  rw [bform] at hb
  change CP _ _ _ a at ha
  have lod := CP.add (CP.add eqH.1 ha) (scaled upper (d-μ s) (Nat.sub_le ..))
  have lo := CP.round (p := P - y s) d (d-μ s) (by have := red s; omega) (by
    convert lod using 1
    rw [Nat.cast_sub (red s).le]
    linear_combination hId)
  have hid := CP.add (CP.add (CP.add eqH.2 (scaled simplex d le_rfl)) hb)
    (scaled upper (μ s) (red s).le)
  have hi := CP.round (p := 1-y s-P) d (μ s) (red s) (by
    convert hid using 1
    rw [splitY]
    linear_combination -hId)
  have fin := CP.round (p := -y s) 2 1 (by decide) (by
    convert CP.add lo hi using 1 <;> ring)
  apply fin.budget
  have sz : S.card ≤ Fintype.card J := Finset.card_le_univ _
  dsimp [cutBudget,N]
  norm_num
  nlinarith [Nat.mul_le_mul_right (n+d.log2+3) sz]

/-- Evaluate an integer row at formal polynomials (or at an integer assignment). -/
def combine {I M : Type} [Fintype I] [AddCommGroup M] (m : I → M) :
    (I → ℤ) →ₗ[ℤ] M := Fintype.linearCombination ℤ m
@[simp] theorem combine_single {I M : Type} [Fintype I] [DecidableEq I] [AddCommGroup M]
    (m : I → M) (i : I) : combine m (Pi.single i 1) = m i := by
  simp [combine,Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
theorem combine_int {I : Type} [Fintype I] (m w : I → ℤ) : combine m w = w ⬝ᵥ m := rfl

/-- Size for one deletion, including formation of the unpinned row sum. -/
def deletionBudget (localCost rows block cols : ℕ) :=
  cutBudget (1+rows*(localCost+(rows+block+cols+4)^2+5)+localCost)
    block ((rows+block+cols+4)^2+2)

theorem latticeCut {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    [DecidableEq J] (A : Matrix R C ℤ) (atom : J → C) (s : J) (y : C → Poly V)
    (unit : ∀ i j, (A i j).natAbs ≤ 1)
    (bad : ¬∃ z : C → ℤ, (∀ i, A i ⬝ᵥ z = 0) ∧ ∀ j, z (atom j) = if j = s then 1 else 0)
    (rows : ∀ i, EqCP k G n (combine y (A i)))
    (nonneg : ∀ j, CP k G n (y (atom j))) (upper : CP k G n (1-y (atom s)))
    (simplex : CP k G n (1-∑ j, y (atom j))) :
    CP k G (deletionBudget n (Fintype.card R) (Fintype.card J) (Fintype.card C)) (-y (atom s)) := by
  classical
  let E : Matrix (R ⊕ J) C ℤ := Sum.elim A (fun j => Pi.single (atom j) 1)
  let b : R ⊕ J → ℤ := Sum.elim (fun _ => 0) (fun j => if j=s then 1 else 0)
  have nosol : ¬∃ z, E *ᵥ z = b := by
    rintro ⟨z,eq⟩
    refine bad ⟨z,fun i => congrFun eq (.inl i),fun j => ?_⟩
    have e := congrFun eq (.inr j)
    change (Pi.single (atom j) (1:ℤ)) ⬝ᵥ z = _ at e
    simpa [dotProduct, Pi.single_apply, ite_mul, b] using e
  have eu (i : R ⊕ J) (j : C) : (E i j).natAbs ≤ 1 := by
    cases i with
    | inl i => exact unit i j
    | inr i => change (Pi.single (M := fun _ : C => ℤ) (atom i) 1 j).natAbs ≤ 1
               by_cases h : atom i = j <;> simp [Pi.single_apply,h]
  have bu (i : R ⊕ J) : (b i).natAbs ≤ 1 := by cases i <;> simp [b]; split <;> decide
  obtain ⟨cert⟩ := bounded_obstruction E b eu bu nosol
  let d := cert.d
  let w (i : R ⊕ J) := (cert.weight i).toNat
  have wcast (i : R ⊕ J) : (w i : ℤ) = cert.weight i := Int.toNat_of_nonneg (cert.reduced i).1
  have red (i : R ⊕ J) : w i < d := by have := cert.reduced i; dsimp [w,d]; omega
  have sep : 0 < w (.inr s) := by
    have e : cert.weight ⬝ᵥ b = cert.weight (.inr s) := by
      simp [dotProduct,b,Fintype.sum_sum_type,mul_ite]
    have hh := cert.separates
    rw [e, ← wcast] at hh
    by_contra! h
    exact hh (by simp [Nat.eq_zero_of_le_zero h])
  let D := (Fintype.card R+Fintype.card J+Fintype.card C+4)^2
  have bit : d.log2 ≤ D+2 := by
    have h := cert.size
    simp only [Fintype.card_sum] at h
    have e : (Fintype.card R+Fintype.card J+Fintype.card C+3)^2 ≤ D := by
      dsimp [D]; gcongr <;> omega
    have dd : d ≤ 2^(D+2) := by
      have m := Nat.pow_le_pow_right (by decide : 0<2) e
      have p := Nat.two_pow_pos D
      dsimp [d]; rw [pow_succ, pow_succ]; omega
    simpa using logMono dd
  let H := ∑ i : R, ((w (.inl i) : ℕ) : Poly V)*combine y (A i)
  let u (j : C) := (cert.weight ⬝ᵥ E.col j) / (d:ℤ)
  have coord : (d:ℤ) • u = ∑ i : R ⊕ J, (w i : ℤ) • E i := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, wcast]
    exact Int.mul_ediv_cancel' (cert.columns j)
  have h := congrArg (combine y) coord
  let P := combine y u
  have ident : (d:Poly V)*P = H + ∑ j, (w (.inr j) : Poly V)*y (atom j) := by
    simp only [map_smul, map_sum, map_add, Fintype.sum_sum_type] at h
    change (d:ℤ) • P = (∑ i : R, (w (.inl i):ℤ) • combine y (A i)) +
      ∑ j, (w (.inr j):ℤ) • combine y (Pi.single (atom j) 1) at h
    simpa [H,zsmul_eq_mul] using h
  let N := 1+Fintype.card R*(n+D+5)+n
  have hn : n ≤ N := by dsimp [N]; omega
  have eh : EqCP k G N H := by
    apply EqCP.budget (eqSumCP Finset.univ _ (n := n+D+4) ?_) (by dsimp [N]; nlinarith)
    intro i _
    have bw := (logMono (red (.inl i)).le).trans bit
    exact ⟨(CP.scale _ (rows i).1).budget (by omega),
      by simpa using (CP.scale (w (.inl i)) (rows i).2).budget (show n+(w (.inl i)).log2+2 ≤ n+D+4 by omega)⟩
  apply (pinCut (fun j => w (.inr j)) s P H (fun j => y (atom j)) sep
    (fun j => red _) ident eh (fun j => (nonneg j).budget hn) (upper.budget hn) (simplex.budget hn)).budget
  dsimp [deletionBudget,cutBudget,N,D] at *
  gcongr
end CohProof
