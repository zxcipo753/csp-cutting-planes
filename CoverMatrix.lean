import ParallelCut
import Marginals
noncomputable section
open Question13.Coh Matrix
open scoped BigOperators Matrix
namespace CohProof
abbrev Cell (X A : Type) (k : ℕ) := (U : Ctx X k) × Assignment A U.val
abbrev Edge (X A : Type) (k : ℕ) := {p : Cell X A k × X //
  p.2 ∉ p.1.1.val ∧ p.1.1.val.card < k}
abbrev Rows (X A : Type) (k : ℕ) := Cell X A k ⊕ Edge X A k
variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {k : ℕ}
def bigger (U : Ctx X k) (x : X) (hx : x ∉ U.val) (h : U.val.card < k) : Ctx X k :=
  ⟨insert x U.val,by rw [Finset.card_insert_of_notMem hx]; omega⟩
def child (e : Edge X A k) (a : A) : Cell X A k :=
  ⟨bigger e.val.1.1 e.val.2 e.property.1 e.property.2,
   (splitAssign e.property.1).symm (e.val.1.2,a)⟩
theorem child_inj (e : Edge X A k) : Function.Injective (child e) := by
  intro a b h
  have hh := (Sigma.mk.inj_iff.mp h).2
  have eq : (splitAssign e.property.1).symm (e.val.1.2,a) =
      (splitAssign e.property.1).symm (e.val.1.2,b) := eq_of_heq hh
  exact congrArg Prod.snd ((splitAssign e.property.1).symm.injective eq)

def system (S : Finset (Cell X A k)) : Matrix (Rows X A k) (Cell X A k) ℤ :=
  Sum.elim (fun i => if i ∈ S then 0 else Pi.single i 1)
    (fun e => Pi.single e.val.1 1 - ∑ a, Pi.single (child e a) 1)

theorem system_unit (S : Finset (Cell X A k)) (i j) : ((system S) i j).natAbs ≤ 1 := by
  classical
  rcases i with i | e
  · change ((if i ∈ S then 0 else Pi.single i 1 : Cell X A k → ℤ) j).natAbs ≤ 1
    split_ifs <;> by_cases eq : i = j <;> simp [Pi.single_apply,eq]
  · change (Pi.single (M := fun _ : Cell X A k => ℤ) e.val.1 1 j - (∑ a, Pi.single (child e a) (1:ℤ) : Cell X A k → ℤ) j).natAbs ≤ 1
    rw [Finset.sum_apply]
    have bin : (∑ a, Pi.single (M := fun _ : Cell X A k => ℤ) (child e a) 1 j) = 0 ∨
        (∑ a, Pi.single (M := fun _ : Cell X A k => ℤ) (child e a) 1 j) = 1 := by
      by_cases mem : ∃ a, child e a = j
      · obtain ⟨a,rfl⟩ := mem
        right
        simp [Pi.single_apply,(child_inj e).eq_iff]
      · left
        simp [Pi.single_apply,not_exists.mp mem]
    rcases bin with h | h <;> rw [h] <;>
      by_cases eq : e.val.1 = j <;> simp [Pi.single_apply,eq]

def cellsKept (S : Finset (Cell X A k)) : Kept (fun _ : X => A) k :=
  fun U => {t | (⟨U,t⟩ : Cell X A k) ∈ S}

private theorem push_fiber {B T Z : Type} [Fintype B] [Fintype T] [Fintype Z]
    (f : B ≃ T × Z) (w : B →₀ ℤ) (t : T) :
    Finsupp.mapDomain (fun i => (f i).1) w t = ∑ a, w (f.symm (t,a)) := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [← f.symm.sum_comp (fun i => Finsupp.single (f i).1 (w i) t), Fintype.sum_prod_type]
  simp [Finsupp.single_apply, Finset.sum_ite_irrel]

theorem all_marginals (w : Weights (fun _ : X => A) k)
    (one : ∀ (U : Ctx X k) (x : X) (hx : x ∉ U.val) (hk : U.val.card < k),
      Finsupp.mapDomain (res (D := fun _ : X => A) (Finset.subset_insert x U.val))
        (w (bigger U x hx hk)) = w U)
    (U V : Ctx X k) (h : U.val ⊆ V.val) : Finsupp.mapDomain (res h) (w V) = w U := by
  classical
  induction sz : V.val.card using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases eq : U = V
    · subst V; exact Finsupp.mapDomain_id
    have sub : U.val ⊂ V.val := Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => eq (Subtype.ext e)⟩
    obtain ⟨x,hx,hxu⟩ := Finset.exists_of_ssubset sub
    let W : Ctx X k := ⟨V.val.erase x,(Finset.card_le_card (Finset.erase_subset ..)).trans V.property⟩
    have hw : U.val ⊆ W.val := by intro y hy; exact Finset.mem_erase.mpr ⟨fun e => hxu (e ▸ hy),h hy⟩
    have small : W.val.card < V.val.card := Finset.card_erase_lt_of_mem hx
    have nx : x ∉ W.val := by simp [W]
    have hk := small.trans_le V.property
    have ev : bigger W x nx hk = V := Subtype.ext (Finset.insert_erase hx)
    have step : Finsupp.mapDomain (res (D := fun _ : X => A) (Finset.erase_subset x V.val))
        (w V) = w W := by
      have transfer (Z : Ctx X k) (e : bigger W x nx hk = Z) (inc : W.val ⊆ Z.val) :
          Finsupp.mapDomain (res (D := fun _ : X => A) inc) (w Z) = w W := by
        subst Z; exact one W x nx hk
      exact transfer V ev _
    calc
      _ = Finsupp.mapDomain (res hw) (Finsupp.mapDomain (res (Finset.erase_subset x V.val)) (w V)) :=
        Finsupp.mapDomain_comp
      _ = _ := by rw [step]; exact ih W.val.card (by omega) W hw rfl

/-- Every integral solution of the full pinned matrix supplies exactly the
supported compatible Finsupp family required by Question 13. -/
theorem solution_ext (S : Finset (Cell X A k)) (c : Cell X A k) (z : Cell X A k → ℤ)
    (eqs : ∀ i, (system S) i ⬝ᵥ z = 0)
    (pin : ∀ j, z ⟨c.1,j⟩ = if j=c.2 then 1 else 0) :
    Paper.ZExt (cellsKept S) c.1 c.2 := by
  classical
  let w : Weights (fun _ : X => A) k := fun U =>
    Finsupp.equivFunOnFinite.symm (fun t => z ⟨U,t⟩)
  have form (U : Ctx X k) (t : Assignment A U.val) : w U t = z ⟨U,t⟩ := rfl
  have row (i : Rows X A k) : combine z (system S i) = 0 := eqs i
  refine ⟨w, ?_, all_marginals w ?_, ?_⟩
  · intro U t mem
    change (⟨U,t⟩ : Cell X A k) ∈ S
    by_contra out
    have zero := row (.inl ⟨U,t⟩)
    change combine z (if (⟨U,t⟩ : Cell X A k) ∈ S then 0 else Pi.single ⟨U,t⟩ 1) = 0 at zero
    simp [out] at zero
    exact Finsupp.mem_support_iff.mp mem (by rw [form,zero])
  · intro U x hx hk
    ext t
    let e : Edge X A k := ⟨(⟨U,t⟩,x),hx,hk⟩
    have hz := row (.inr e)
    change combine z (Pi.single e.val.1 1 - ∑ a, Pi.single (child e a) 1) = 0 at hz
    simp only [map_sub,map_sum,combine_single,sub_eq_zero] at hz
    change Finsupp.mapDomain (fun i => (splitAssign hx i).1) (w (bigger U x hx hk)) t = _
    exact (push_fiber (splitAssign hx) (w (bigger U x hx hk)) t).trans hz.symm
  · ext t
    rw [form, Finsupp.single_apply]
    by_cases h : t = c.2 <;> simpa [h, Ne.symm, eq_comm] using pin t

theorem rowCP {P : Instance X (fun _ => A)} {G : Set (Poly (X×A))}
    (S : Finset (Cell X A k)) (input : ∀ p, Direct P p → p ∈ G)
    (removed : ∀ i : Cell X A k, i ∉ S → -mon i.2 ∈ G) (r : Rows X A k) :
    EqCP k G (localCost (Fintype.card A) k) (combine (fun i : Cell X A k => mon i.2) (system S r)) := by
  classical
  rcases r with i | e
  · change EqCP _ _ _ (combine _ (if i ∈ S then 0 else Pi.single i 1))
    split_ifs with h
    · simp only [map_zero,EqCP,neg_zero,and_self]
      exact CP.zero.budget (by dsimp [localCost]; omega)
    · rw [combine_single]
      refine ⟨((monBounds input i.2 i.1.property).1).budget ?_,(CP.given (removed _ h)).budget ?_⟩
      all_goals dsimp [localCost,illegalCost]; ring_nf; omega
  · change EqCP _ _ _ (combine _ (Pi.single e.val.1 1 - ∑ a, Pi.single (child e a) 1))
    simp only [map_sub,map_sum,combine_single]
    apply (coverEq input e.property.1 e.val.1.2 e.property.2).budget
    dsimp [localCost,illegalCost]; ring_nf; omega
end CohProof
