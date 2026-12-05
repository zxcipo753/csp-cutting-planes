import EndToEnd
noncomputable section
open MvPolynomial Question13.Coh
open scoped BigOperators
namespace CohProof
theorem Checked.sound {V : Type} {k F T b} (ok : Checked (V := V) k F T b) (x : V → ℤ)
    (binary : ∀ s, x s = 0 ∨ x s = 1) (inputs : ∀ p ∈ F, 0 ≤ eval x p) :
    ∀ p ∈ T.map Prod.snd, 0 ≤ eval x p := by
  induction ok with
  | nil => simp
  | @push T b i p old step ih =>
    intro z hz
    obtain h | h := List.mem_cons.mp hz
    · subst z
      have get {j r} (hr : lineAt T j = some r) := ih r (lookup_mem.mpr ⟨j,hr⟩)
      cases step with
      | input h => exact inputs _ (List.mem_iff_getElem?.mpr ⟨_,h⟩)
      | zero => simp
      | one => simp
      | add a b => simpa using add_nonneg (get a) (get b)
      | scale d a => simpa using mul_nonneg (show (0:ℤ) ≤ d by positivity) (get a)
      | @divide i p d r lt a =>
        have pre := get a
        simp only [map_add,map_mul,map_natCast] at pre
        by_contra! hn
        change eval x p < 0 at hn
        have h := mul_le_mul_of_nonneg_left (show eval x p ≤ -1 by omega) (show (0:ℤ) ≤ d by positivity)
        omega
      | literal v a _ => rcases binary v with hv | hv <;> simp [hv,get a]
    · exact ih _ h

/-- The actual premise list admits a Boolean model exactly when the relational
instance has a homomorphism. False nullaries and empty domains are included. -/
theorem onehot_models_iff_hom (σ : Question13.Relational.Signature) {X A : Type}
    [Fintype X] [DecidableEq X] [Fintype A] (I : Question13.Relational.Structure σ X)
    (B : Question13.Relational.Structure σ A) :
    (∃ z : X×A → ℤ, (∀ v, z v=0 ∨ z v=1) ∧
      ∀ p ∈ directList (Question13.Relational.toInstance I B), 0 ≤ eval z p) ↔
    ∃ f, Question13.Relational.Hom I B f := by
  classical
  let P := Question13.Relational.toInstance I B
  constructor
  · rintro ⟨z,bin,h⟩
    have hit (v : X) : ∃ a, z (v,a)=1 := by
      by_contra! no
      have zeros (a : A) : z (v,a)=0 := (bin _).resolve_right (no a)
      have t := h _ ((directList_spec P).mpr (.alo v))
      simp [bit,zeros] at t
    choose f hf using hit
    refine ⟨f,(Question13.Relational.sol_iff_hom I B f).mp ?_⟩
    change ∀ c, proj (P.scope c) f ∈ P.rel c
    intro c
    by_contra out
    have t := h _ ((directList_spec P).mpr (.forbid c (proj (P.scope c) f) out))
    simp [bit,proj,hf] at t
  · rintro ⟨f,hf⟩
    have sol : f ∈ P.Sol := (Question13.Relational.sol_iff_hom I B f).mpr hf
    let z (i : X×A) : ℤ := if f i.1=i.2 then 1 else 0
    refine ⟨z,fun v => by dsimp [z]; split <;> simp,fun p hp => ?_⟩
    have mem := (directList_spec P).mp hp
    cases mem with
    | low v a => simp [bit,z]; split <;> decide
    | high v a => simp [bit,z]; split <;> decide
    | alo v => simp [bit,z]
    | amo v a b ne => by_cases ha : f v=a <;> by_cases hb : f v=b <;> simp_all [bit,z]
    | forbid c t out =>
      have different : ∃ i : P.scope c, f i.val ≠ t i := by
        by_contra! allEq; exact out (show t ∈ P.rel c from (show proj (P.scope c) f = t from funext allEq) ▸ sol c)
      obtain ⟨i,hi⟩ := different
      let S := Finset.univ.erase i
      have sum := Finset.sum_erase_add Finset.univ (fun j : P.scope c => z (j.val,t j)) (Finset.mem_univ i)
      have lim : (∑ j ∈ S, z (j.val,t j)) ≤ (S.card : ℤ) := by
        simpa using Finset.sum_le_sum (s := S) (g := fun _ => (1:ℤ)) (fun j _ => by dsimp [z]; split <;> decide)
      have size : S.card+1 = (P.scope c).card := by simpa [S] using Finset.card_erase_add_one (Finset.mem_univ i)
      have zero : z (i.val,t i) = 0 := by simp [z,hi]
      rw [zero,add_zero] at sum
      simp only [map_sub,map_natCast,map_one,map_sum,bit,eval_X]
      change (∑ j ∈ S, z (j.val,t j)) = _ at sum
      omega
#print axioms Checked.sound
#print axioms onehot_models_iff_hom
end CohProof
