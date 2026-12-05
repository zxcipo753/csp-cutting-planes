import LatticeBound
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.Int.ModEq
noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace CohProof
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem rational_character (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (bad : ¬∃ z, A *ᵥ z = b) :
    ∃ (l : ι → ℚ) (v : κ → ℤ), (ratMat A)ᵀ *ᵥ l = ratVec v ∧
      ∀ m : ℤ, l ⬝ᵥ ratVec b ≠ (m : ℚ) := by
  classical
  let H := A.mulVecLin.range.toAddSubgroup
  let π := QuotientAddGroup.mk' H
  have out : π b ≠ 0 := fun h => bad ((QuotientAddGroup.eq_zero_iff b).mp h)
  obtain ⟨φ,diff⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero out
  let ψ : (ι → ℤ) →+ AddCircle (1:ℚ) :=
    (show ((ι → ℤ) ⧸ H) →+ AddCircle (1:ℚ) from φ).comp π
  choose l hl using fun i : ι => (QuotientAddGroup.mk_surjective :
      Function.Surjective (fun x : ℚ => (x : AddCircle (1:ℚ)))) (ψ (Pi.single i 1))
  have formula (u : ι → ℤ) : ((l ⬝ᵥ ratVec u : ℚ) : AddCircle (1:ℚ)) = ψ u := by
    have decomp : ∑ i, u i • Pi.single i (1 : ℤ) = u := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    change (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1:ℚ)) (∑ i, l i * (u i : ℚ)) = ψ u
    conv_rhs => rw [← decomp, map_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, ← hl]
    change (↑(l i * (u i : ℚ)) : AddCircle (1:ℚ)) = _
    rw [mul_comm, ← zsmul_eq_mul, ← AddCircle.coe_zsmul]
  have col (j : κ) : ψ (A.col j) = 0 := by
    have h : A.col j ∈ H := by
      use Pi.single j 1
      ext i; simp [Matrix.mulVec, Matrix.col, dotProduct, Pi.single_apply]
    change φ (π (A.col j)) = 0
    rw [show π (A.col j) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr h]
    exact map_zero _ 
  have lifts (j : κ) : ∃ n : ℤ, (n : ℚ) = l ⬝ᵥ ratVec (A.col j) := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℚ)).mp ((formula _).trans (col j))
    exact ⟨n, by simpa using hn⟩
  choose v hv using lifts
  refine ⟨l,v,funext (fun j => ?_),fun m hm => diff ?_⟩
  · change (ratVec (A.col j)) ⬝ᵥ l = (v j : ℚ)
    rw [dotProduct_comm, ← hv]
  · change ψ b = 0
    rw [← formula, hm]
    apply (AddCircle.coe_eq_zero_iff (1:ℚ)).mpr
    exact ⟨m, by simp⟩

/-- A nonmembership witness reduced modulo its modulus. Both the modulus and
each coordinate have at most a quadratic number of bits in the matrix dimensions. -/
structure ModularObstruction (A : Matrix ι κ ℤ) (b : ι → ℤ) where
  d : ℕ
  positive : 1 < d
  size : d ≤ 2 ^ ((Fintype.card ι + Fintype.card κ + 3)^2) + 1
  weight : ι → ℤ
  reduced : ∀ i, 0 ≤ weight i ∧ weight i < (d : ℤ)
  columns : ∀ j, (d : ℤ) ∣ weight ⬝ᵥ A.col j
  separates : ¬(d : ℤ) ∣ weight ⬝ᵥ b

theorem bounded_obstruction (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (unit : ∀ i j, (A i j).natAbs ≤ 1) (rhs : ∀ i, (b i).natAbs ≤ 1)
    (bad : ¬∃ z, A *ᵥ z = b) : Nonempty (ModularObstruction A b) := by
  classical
  let cap := 2 ^ ((Fintype.card ι + Fintype.card κ + 3)^2) + 1
  suffices raw : ∃ (d : ℕ) (w : ι → ℤ), 0 < d ∧ d ≤ cap ∧
      (∀ j, (d:ℤ) ∣ w ⬝ᵥ A.col j) ∧ ¬(d:ℤ) ∣ w ⬝ᵥ b by
    obtain ⟨d,w,hd,sz,cols,sep⟩ := raw
    have dz : 0 < (d : ℤ) := by exact_mod_cast hd
    let u := fun i => w i % (d:ℤ)
    have same (v : ι → ℤ) : (d:ℤ) ∣ (w ⬝ᵥ v) - (u ⬝ᵥ v) := by
      rw [← sub_dotProduct]
      exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left
        (show (d:ℤ) ∣ w i - w i % (d:ℤ) from ⟨w i / (d:ℤ), by have := Int.emod_add_mul_ediv (w i) (d:ℤ); omega⟩) _)
    have equivalent (v : ι → ℤ) : (d:ℤ) ∣ u ⬝ᵥ v ↔ (d:ℤ) ∣ w ⬝ᵥ v := by
      constructor
      · intro h
        simpa using dvd_add (same v) h
      · intro h
        simpa using dvd_sub h (same v)
    refine ⟨⟨d, ?_, sz,u,fun i => ⟨Int.emod_nonneg _ (ne_of_gt dz), Int.emod_lt_of_pos _ dz⟩,
      fun j => (equivalent _).mpr (cols j), fun h => sep ((equivalent _).mp h)⟩⟩
    by_contra! hn
    have : d = 1 := by omega
    exact sep (by simp [this])
  obtain ⟨l,v,hit,notInt⟩ := rational_character A b bad
  obtain ⟨D,w,hd,sz,eq⟩ := small_denominator Aᵀ v (fun j i => unit i j) l hit
  have scale (j : κ) : w ⬝ᵥ A.col j = (D:ℤ) * v j := by
    rw [dotProduct_comm]
    exact congrFun eq j
  by_cases div : (D : ℤ) ∣ w ⬝ᵥ b
  · obtain ⟨m,hm⟩ := div
    have Dq : (D:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    let u : ι → ℚ := l - (D:ℚ)⁻¹ • ratVec w
    have cw (v' : ι → ℤ) : ratVec w ⬝ᵥ ratVec v' = ((w ⬝ᵥ v' : ℤ) : ℚ) := by
      simp [dotProduct, ratVec]
    have kill (j : κ) : ratVec (A.col j) ⬝ᵥ u = 0 := by
      have h := congrFun hit j
      change ratVec (A.col j) ⬝ᵥ l = (v j : ℚ) at h
      rw [dotProduct_comm] at h ⊢
      simp only [u, sub_dotProduct, smul_dotProduct, h, cw, scale, Int.cast_mul, Int.cast_natCast,
        smul_eq_mul]
      field_simp <;> ring
    have nz : ratVec b ⬝ᵥ u ≠ 0 := by
      rw [dotProduct_comm]
      intro hh
      simp only [u, sub_dotProduct, smul_dotProduct, cw, hm, Int.cast_mul, Int.cast_natCast,
        smul_eq_mul] at hh
      apply notInt m
      field_simp [Dq] at hh
      exact sub_eq_zero.mp hh
    let E : Matrix (Option κ) ι ℤ := fun j => j.elim b A.col
    let f : Option κ → ℤ := fun j => j.elim 1 (fun _ => 0)
    have eu (j : Option κ) (i : ι) : (E j i).natAbs ≤ 1 := by
      cases j with | none => exact rhs i | some j => exact unit i j
    have sx : ratMat E *ᵥ ((ratVec b ⬝ᵥ u)⁻¹ • u) = ratVec f := by
      funext j
      cases j with
      | none => change ratVec b ⬝ᵥ _ = (1:ℚ); rw [dotProduct_smul]; exact inv_mul_cancel₀ nz
      | some j => change ratVec (A.col j) ⬝ᵥ _ = (0:ℚ); rw [dotProduct_smul, kill, smul_zero]
    obtain ⟨t,z,ht,bt,ez⟩ := small_denominator E f eu _ sx
    refine ⟨t+1,z,by omega,?_,fun j => ?_,?_⟩
    · simp only [Fintype.card_option] at bt
      have e : Fintype.card κ + 1 + Fintype.card ι + 2 = Fintype.card ι + Fintype.card κ + 3 := by omega
      dsimp [cap]; rw [e] at bt; omega
    · rw [dotProduct_comm]
      have h := congrFun ez (some j)
      change (A.col j) ⬝ᵥ z = (t:ℤ) * 0 at h
      rw [h,mul_zero]; exact dvd_zero _
    · rw [dotProduct_comm]
      have h := congrFun ez none
      change b ⬝ᵥ z = (t:ℤ) * 1 at h
      rw [h, mul_one, Nat.cast_add_one]
      exact fun dvd => (Int.le_of_dvd (by exact_mod_cast ht) dvd).not_gt (by omega)
  · refine ⟨D,w,hd,?_, fun j => ⟨v j,scale j⟩,div⟩
    dsimp [cap]
    apply sz.trans
    have h : Fintype.card κ + Fintype.card ι + 2 ≤ Fintype.card ι + Fintype.card κ + 3 := by omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left h 2)).trans (Nat.le_succ _)

#print axioms bounded_obstruction
end CohProof
