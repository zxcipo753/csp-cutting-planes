import CoverAudit.PaperQuestion13
import Mathlib.Tactic.Linarith

/-! A bridge to the existing Question 13 library, and the arithmetic core of the
two parallel cuts. This file does not formalize the bit complexity of the compiler. -/

namespace CohPinCut
open Question13.Coh

section
variable {X : Type} [DecidableEq X] {D : X → Type} {k : ℕ}

theorem deletion_iff_pin {P : Instance X D} {S : Kept D k}
    (legal : ∀ V t, t ∈ S V → P.Legal t) (U : Ctx X k) (s : Local D U.1) :
    s ∈ Paper.deletion P S U ↔ Paper.ZExt S U s := by
  constructor
  · intro h
    exact (h U (fun _ h => h)).2.2.2
  · classical
    rintro ⟨w, supp, marg, pin⟩ V inc
    have pinV : w V = Finsupp.single (res inc s) 1 := by
      rw [← marg V U inc, pin, Finsupp.mapDomain_single]
    have memV : res inc s ∈ (w V).support := by simp [pinV]
    have kept := supp V _ memV
    refine ⟨kept, legal V _ kept, ?_, w, supp, marg, pinV⟩
    intro W sub _ _
    have memImage : res inc s ∈ (w W).support.image (res sub) := by
      apply Finsupp.mapDomain_support
      rwa [marg V W sub]
    obtain ⟨t, ht, restrict⟩ := Finset.mem_image.mp memImage
    exact ⟨t, supp W t ht, restrict⟩

def Initial (P : Instance X D) (Der : (U : Ctx X k) → Local D U.1 → Prop) : Prop :=
  ∀ U s, ¬P.Legal s → Der U s

def Step (Der : (U : Ctx X k) → Local D U.1 → Prop) : Prop :=
  ∀ (S : Kept D k) (U : Ctx X k) (s : Local D U.1),
    (∀ V t, t ∉ S V → Der V t) → ¬Paper.ZExt S U s → Der U s

theorem excluded_at_round (P : Instance X D) (Der : (U : Ctx X k) → Local D U.1 → Prop)
    (beginning : Initial P Der) (step : Step Der) (n : ℕ) :
    ∀ U s, s ∉ Paper.rounds P k n U → Der U s := by
  have legalAt (m : ℕ) : ∀ V t, t ∈ Paper.rounds P k m V → P.Legal t := by
    cases m with
    | zero => exact fun _ _ h => h
    | succ m => exact fun V _ h => (h V (fun _ h => h)).2.1
  induction n with
  | zero => exact beginning
  | succ n ih =>
    intro U s absent
    apply step (Paper.rounds P k n) U s ih
    exact fun z => absent ((deletion_iff_pin (legalAt n) U s).mpr z)

end

/-- Interface to the actual MFCS theorem. Every refutation target implementing
the two displayed rules derives all local exclusions, including the empty one. -/
theorem q13_transfer (σ : Question13.Relational.Signature) (A : Type) [Finite A]
    (B : Question13.Relational.Structure σ A)
    (poly : ∃ (s : ℕ) (w : (Fin s → A) → A),
      Question13.Relational.OneException w ∧ Question13.Relational.PreservesTemplate B w) :
    ∃ k, 1 ≤ k ∧ Question13.Relational.bound σ ≤ k ∧
      ∀ (X : Type) [Finite X] [DecidableEq X] (I : Question13.Relational.Structure σ X),
        (¬∃ f, Question13.Relational.Hom I B f) →
        ∀ (Der : (U : Ctx X k) → Local (fun _ => A) U.1 → Prop),
          Initial (Question13.Relational.toInstance I B) Der → Step Der → ∀ U t, Der U t := by
  obtain ⟨k, hk, ar, solves⟩ := Question13.Relational.question13 σ A B poly
  refine ⟨k, hk, ar, ?_⟩
  intro X _ _ I noHom Der init next U t
  let P := Question13.Relational.toInstance I B
  obtain ⟨n, stable⟩ := Paper.rounds_stabilize P (k := k)
  apply excluded_at_round P Der init next n U t
  intro mem
  rw [stable n le_rfl] at mem
  exact noHom ((solves X I).mpr ⟨U, t, mem⟩)

/-- Derive T >= 1 from dL >= c and d(T-L) >= -c whenever c = dq+r and
0 < r < d. Both applications of integral rounding use only the input bounds. -/
theorem two_parallel_cuts (d q r L T : ℤ) (hd : 0 < d) (hr : 0 < r) (hlt : r < d)
    (lo : d*q+r ≤ d*L) (hi : -(d*q+r) ≤ d*(T-L)) : 1 ≤ T := by
  have lower : q+1 ≤ L := by
    by_contra! h
    have hx : L ≤ q := by omega
    have := mul_le_mul_of_nonneg_left hx (le_of_lt hd)
    linarith
  have upper : -q ≤ T-L := by
    by_contra! h
    have hx : T-L ≤ -q-1 := by omega
    have hh := mul_le_mul_of_nonneg_left hx (le_of_lt hd)
    simp only [mul_sub, mul_neg, mul_one] at hh hi
    linarith
  omega

/-- Algebraic input for the CG pair. The flag can select the positive-residue
class by setting it to one there and zero elsewhere. -/
theorem residue_cover {ι : Type} [Fintype ι] (d q r L : ℤ) (z a flag : ι → ℤ)
    (hd : 0 < d) (hr : 0 < r) (hlt : r < d) (hz : ∀ i, 0 ≤ z i)
    (ha : ∀ i, 0 ≤ a i) (cap : ∀ i, a i ≤ d * flag i)
    (identity : d * L = d*q+r + ∑ i, a i * z i) : 1 ≤ ∑ i, flag i * z i := by
  have lower : 0 ≤ ∑ i, a i * z i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hz i)
  have upper : (∑ i, a i * z i) ≤ d * ∑ i, flag i * z i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (cap i) (hz i)
  apply two_parallel_cuts d q r L _ hd hr hlt
  · linarith
  · rw [mul_sub]
    linarith

#print axioms deletion_iff_pin
#print axioms excluded_at_round
#print axioms q13_transfer
#print axioms two_parallel_cuts
#print axioms residue_cover
#check Question13.Relational.question13

end CohPinCut
