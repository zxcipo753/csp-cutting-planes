import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace CohProof
abbrev Poly (V : Type) := MvPolynomial V ℤ
variable {V : Type}

/-- Lines are normalized polynomials `p ≥ 0` in the original variables.
`save` names an earlier line for reuse. `budget` only enlarges the resource index.
The other constructors are ordinary syntactic bounded-degree CP instructions. -/
inductive CP (k : ℕ) : Set (Poly V) → ℕ → Poly V → Prop where
  | given {G p} : p ∈ G → CP k G 1 p
  | zero {G} : CP k G 1 0
  | one {G} : CP k G 1 1
  | add {G n m p q} : CP k G n p → CP k G m q → CP k G (n+m+1) (p+q)
  | scale {G n p} (d : ℕ) : CP k G n p → CP k G (n+d.log2+2) (d*p)
  | round {G n p} (d r : ℕ) : r < d → CP k G n (d*p+r) →
      CP k G (n+2*(d.log2+2)) p
  | literal {G n p} (v : V) : (p * X v).totalDegree ≤ k → CP k G n p →
      CP k G (n+1) (p * X v)
  | save {G n m p q} : CP k G n p → CP k (insert p G) m q → CP k G (n+m) q
  | budget {G n m p} : CP k G n p → n ≤ m → CP k G m p

variable {k n m : ℕ} {G : Set (Poly V)} {p q : Poly V}
theorem CP.mono (h : CP k G n p) {H} (sub : G ⊆ H) : CP k H n p := by
  induction h generalizing H with
  | given hp => exact .given (sub hp)
  | zero => exact .zero
  | one => exact .one
  | add _ _ l r => exact .add (l sub) (r sub)
  | scale d _ ih => exact .scale d (ih sub)
  | round d r lt _ ih => exact .round d r lt (ih sub)
  | literal v deg _ ih => exact .literal v deg (ih sub)
  | save _ _ l r => exact .save (l sub) (r (Set.insert_subset_insert sub))
  | budget _ hn ih => exact .budget (ih sub) hn

theorem sumCP {ι : Type} (s : Finset ι) (f : ι → Poly V)
    (hs : ∀ i ∈ s, CP k G n (f i)) : CP k G (1+s.card*(n+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CP.zero (V := V) (k := k) (G := G))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    apply (CP.add (hs a (by simp)) (ih (fun i hi => hs i (by simp [hi])))).budget
    simp [Nat.add_mul]; omega

theorem liftCP {ι : Type} (s : Finset ι) (v : ι → V) (h : CP k G n p)
    (deg : p.totalDegree + s.card ≤ k) :
    CP k G (n+s.card) (p * ∏ i ∈ s, X (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at deg ⊢
    rw [Finset.prod_insert ha, mul_comm (X (v a)) (∏ x ∈ s, X (v x)), ← mul_assoc]
    apply CP.budget (CP.literal (v a) ?_ (ih (by omega))) (by omega)
    have h1 := MvPolynomial.totalDegree_mul (p * ∏ i ∈ s, X (v i)) (X (v a))
    have h2 := MvPolynomial.totalDegree_mul p (∏ i ∈ s, X (v i))
    have h3 := MvPolynomial.totalDegree_finsetProd (R := ℤ) s (fun i => X (v i))
    simp only [MvPolynomial.totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at h1 h3
    omega

/-- The two orientations of an equation. -/
def EqCP (k : ℕ) (G : Set (Poly V)) (n : ℕ) (p : Poly V) := CP k G n p ∧ CP k G n (-p)
theorem EqCP.symm (h : EqCP k G n p) : EqCP k G n (-p) := ⟨h.2, by simpa using h.1⟩
theorem EqCP.budget (h : EqCP k G n p) (le : n ≤ m) : EqCP k G m p :=
  ⟨h.1.budget le,h.2.budget le⟩
theorem EqCP.add (h : EqCP k G n p) (g : EqCP k G m q) : EqCP k G (n+m+1) (p+q) :=
  ⟨.add h.1 g.1, by simpa [neg_add, add_comm] using CP.add h.2 g.2⟩
theorem eqSumCP {ι : Type} (s : Finset ι) (f : ι → Poly V)
    (hs : ∀ i ∈ s, EqCP k G n (f i)) : EqCP k G (1+s.card*(n+1)) (∑ i ∈ s, f i) :=
  ⟨sumCP _ _ fun i hi => (hs i hi).1,
   by simpa using sumCP s (fun i => -f i) (fun i hi => (hs i hi).2)⟩
theorem liftEqCP {ι : Type} (s : Finset ι) (v : ι → V) (h : EqCP k G n p)
    (deg : p.totalDegree + s.card ≤ k) :
    EqCP k G (n+s.card) (p * ∏ i ∈ s, X (v i)) :=
  ⟨liftCP s v h.1 deg,by simpa using liftCP s v h.2 (by simpa using deg)⟩

/-- A single directed division, with the quotient line uniquely determined by
the input and the divisor. -/
theorem divideCP {d : ℕ} {c : ℤ} (h : CP k G n ((d : ℕ)*p - (c : ℤ))) (hd : 0 < d) :
    CP k G (n+2*(d.log2+2)) (p + ((-c / (d:ℤ) : ℤ) : Poly V)) := by
  let r : ℤ := (-c) % (d:ℤ)
  have hz : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
  have lt : r < (d:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hd)
  apply CP.round d r.toNat (by omega)
  have hr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hz
  have he := Int.emod_add_mul_ediv (-c) (d:ℤ)
  change r + _ = _ at he
  have cast := congrArg (fun z : ℤ => (z : Poly V)) he
  push_cast at cast
  rw [show (r.toNat : Poly V) = (r : Poly V) by exact_mod_cast hr]
  convert h using 1 <;> linear_combination cast

/-- Soundness over Boolean inputs. -/
theorem CP.sound (h : CP k G n p) (x : V → ℤ) (binary : ∀ v, x v = 0 ∨ x v = 1)
    (trueG : ∀ z ∈ G, 0 ≤ MvPolynomial.eval x z) : 0 ≤ MvPolynomial.eval x p := by
  induction h with
  | given mem => exact trueG _ mem
  | zero => simp
  | one => simp
  | add _ _ h g => simpa using add_nonneg (h trueG) (g trueG)
  | scale d _ ih => simpa using mul_nonneg (show (0:ℤ) ≤ d by positivity) (ih trueG)
  | round d r lt _ ih =>
    specialize ih trueG
    simp only [map_add, map_mul, map_natCast] at ih
    by_contra! hn
    rename_i pp _
    have h1 : MvPolynomial.eval x pp ≤ -1 := by omega
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℤ) ≤ d by positivity)
    omega
  | literal v _ _ ih =>
    rcases binary v with hv | hv <;> simp [hv, ih trueG]
  | save hp hq ihp ihq =>
    apply ihq; intro z hz; rcases hz with rfl | hz
    · exact ihp trueG
    · exact trueG _ hz
  | budget _ _ ih => exact ih trueG
end CohProof
