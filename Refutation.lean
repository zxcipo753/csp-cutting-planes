import CoverMatrix
import Mathlib.Algebra.Polynomial.Eval.Defs
noncomputable section
open Question13.Coh Matrix
open scoped BigOperators
namespace CohProof
variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {k : ℕ}

theorem contextCount : Fintype.card (Ctx X k) ≤ (Fintype.card X+1)^k := by
  classical
  let enc (U : Ctx X k) (i : Fin k) : Option X :=
    if h : i.val < U.val.card then some ((U.val.equivFin.symm ⟨i.val,h⟩).val) else none
  have inside (U : Ctx X k) (x : X) : x ∈ U.val ↔ ∃ i, enc U i = some x := by
    constructor
    · intro hx
      let j := U.val.equivFin ⟨x,hx⟩
      refine ⟨⟨j.val,j.isLt.trans_le U.property⟩,?_⟩
      simp [enc,j.isLt,j]
    · rintro ⟨i,hi⟩
      dsimp [enc] at hi
      split at hi
      · cases hi; exact Subtype.property _
      · contradiction
  have inj : Function.Injective enc := by
    intro S T eq
    apply Subtype.ext; ext x
    rw [inside S,inside T,eq]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc inj

def cellsBound (q k n : ℕ) := (n+1)^k * blockCount q k

theorem countCells : Fintype.card (Cell X A k) ≤ cellsBound (Fintype.card A) k (Fintype.card X) := by
  classical
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum (fun U _ => assignmentCount (A := A) U.val U.property)).trans
  simpa [cellsBound] using Nat.mul_le_mul_right (blockCount (Fintype.card A) k)
    (contextCount (X := X) (k := k))

theorem countRows : Fintype.card (Rows X A k) ≤
    cellsBound (Fintype.card A) k (Fintype.card X)*(Fintype.card X+1) := by
  classical
  have edge := Fintype.card_le_of_injective (fun e : Edge X A k => e.val) Subtype.val_injective
  rw [Fintype.card_sum]
  simp only [Fintype.card_prod] at edge
  have h := countCells (X := X) (A := A) (k := k)
  nlinarith [Nat.mul_le_mul_right (Fintype.card X) h]

def stepBound (q k n : ℕ) :=
  let m := cellsBound q k n
  deletionBudget (localCost q k) (m*(n+1)) (blockCount q k) m + illegalCost k

/-- Explicit nonnegative-coefficient polynomial for the primitive instruction
budget, including binary parameters. The argument is the number of vertices. -/
def proofPolynomial (q k : ℕ) : Polynomial ℕ :=
  let N := Polynomial.X (R := ℕ)
  let B := Polynomial.C (blockCount q k)
  let M := (N+1)^k*B
  let R := M*(N+1)
  let L := Polynomial.C (localCost q k)
  let D := (R+B+M+4)^2
  let H := 1+R*(L+D+5)+L
  1+M*(40*(B+2)*(H+(D+2)+6) + Polynomial.C (illegalCost k))

theorem eval_proofPolynomial (q k n : ℕ) : (proofPolynomial q k).eval n =
    1+cellsBound q k n * stepBound q k n := by
  simp [proofPolynomial,stepBound,deletionBudget,cutBudget,cellsBound,Polynomial.eval_natCast]

theorem reject_refutation (P : Instance X (fun _ => A))
    (bad : ¬ Paper.acceptsDefinition4 P k) :
    CP k {p | Direct P p} ((proofPolynomial (Fintype.card A) k).eval (Fintype.card X)) (-1) := by
  classical
  let q := Fintype.card A
  let n := Fintype.card X
  let D := stepBound q k n
  let L := localCost q k
  let empty : Cell X A k := ⟨⟨∅,by simp⟩,fun i => False.elim (Finset.notMem_empty i.val i.property)⟩
  have emp : mon empty.2 = (1:Poly (X×A)) := by simp [empty,mon]
  have lose (S : Finset (Cell X A k)) (live : empty ∈ S) :
      ∃ c ∈ S, ¬P.Legal c.2 ∨ ¬Paper.ZExt (cellsKept S) c.1 c.2 := by
    by_contra! keep
    have legal : ∀ U t, t ∈ cellsKept S U → P.Legal t :=
      fun U t h => (keep ⟨U,t⟩ h).1
    have post : cellsKept S ≤ Paper.deletion P (cellsKept S) := by
      intro U t ht
      exact (CohPinCut.deletion_iff_pin legal U t).mpr (keep ⟨U,t⟩ ht).2
    exact bad ⟨empty.1,empty.2,cellsKept S,post,live⟩
  have eliminate (S : Finset (Cell X A k)) (G : Set (Poly (X×A)))
      (input : ∀ p, Direct P p → p ∈ G) (removed : ∀ c : Cell X A k, c ∉ S → -mon c.2 ∈ G) :
      CP k G (1+S.card*D) (-1) := by
    induction sz : S.card using Nat.strong_induction_on generalizing S G with
    | h z ih =>
      by_cases live : empty ∈ S
      · obtain ⟨c,hc,fail⟩ := lose S live
        have cut : CP k G D (-mon c.2) := by
          rcases fail with ill | pin
          · apply (illegalCP input c.2 c.1.property ill).budget
            dsimp [D,stepBound]; omega
          · have lc : k+2 ≤ L ∧ 1+k*(k+4) ≤ L := by
              dsimp [L,localCost,illegalCost]; constructor <;> ring_nf <;> omega
            have row := rowCP S input removed
            let atom (t : Assignment A c.1.val) : Cell X A k := ⟨c.1,t⟩
            have exclusion := latticeCut (system S) atom c.2 (fun i : Cell X A k => mon i.2)
              (system_unit S) (by rintro ⟨v,hv,hp⟩; exact pin (solution_ext S c v hv hp))
              row (fun j => ((monBounds input j c.1.property).1).budget lc.1)
              (((monBounds input c.2 c.1.property).2).budget lc.2) (simplexCP input c.1.val c.1.property).1
            apply exclusion.budget
            apply Nat.le_add_right_of_le
            dsimp [deletionBudget,cutBudget]
            have hrows := countRows (X := X) (A := A) (k := k)
            have hcol := countCells (X := X) (A := A) (k := k)
            have hblock := assignmentCount (A := A) c.1.val c.1.property
            dsimp [D,stepBound,q,n] at *
            gcongr
        have dec := Finset.card_erase_lt_of_mem hc
        have tail := ih (S.erase c).card (by omega) (S.erase c) (insert (-mon c.2) G)
          (fun p h => Set.mem_insert_of_mem _ (input p h)) (by
            intro i out
            by_cases h : i = c
            · subst i; exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (removed i (by simpa [h] using out))) rfl
        apply (CP.save cut tail).budget
        have ce := Finset.card_erase_add_one hc
        rw [← sz, ← ce]; simp [Nat.add_mul, Nat.add_comm, Nat.add_left_comm]
      · have h := CP.given (k := k) (removed empty live)
        rw [emp] at h
        exact h.budget (by omega)
  rw [eval_proofPolynomial]
  apply (eliminate Finset.univ {p | Direct P p} (fun _ h => h) (by simp)).budget
  simpa [D,q,n] using Nat.add_le_add_left (Nat.mul_le_mul_right D (countCells (X := X) (A := A) (k := k))) 1

/-- Polynomial signed CP(k) instruction refutations on the direct one-hot CNF. -/
theorem wnu_refutations (σ : Question13.Relational.Signature) (A : Type) [Fintype A] [DecidableEq A]
    (B : Question13.Relational.Structure σ A)
    (wnu : ∃ s w, Question13.Relational.OneException (s := s) w ∧
      Question13.Relational.PreservesTemplate B w) :
    ∃ k : ℕ, 1 ≤ k ∧ Question13.Relational.bound σ ≤ k ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (I : Question13.Relational.Structure σ X),
        (¬∃ f, Question13.Relational.Hom I B f) →
          CP k {p | Direct (Question13.Relational.toInstance I B) p}
            ((proofPolynomial (Fintype.card A) k).eval (Fintype.card X)) (-1) := by
  obtain ⟨k,hk,arity,decides⟩ := Question13.Relational.question13 σ A B wnu
  exact ⟨k,hk,arity,fun X _ _ I bad => reject_refutation _ (fun pos => bad ((decides X I).mpr pos))⟩

#print axioms wnu_refutations
end CohProof
