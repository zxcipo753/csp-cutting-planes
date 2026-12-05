import CoefficientBits
noncomputable section
open Question13.Coh MvPolynomial
open scoped BigOperators
namespace CohProof
variable {V : Type}
private theorem flat_bound {I : Type} (l : List I) (f : I → List Bool) (B : ℕ)
    (h : ∀ i ∈ l, (f i).length ≤ B) : (l.flatMap f).length ≤ l.length*B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The printed polynomial lists a sign, a binary magnitude, and a
length-prefixed list of variable indices for each nonzero monomial. -/
def termBits [Fintype V] (p : Poly V) (m : V →₀ ℕ) : List Bool :=
  let coeff := p.coeff m
  let xs := m.toMultiset.toList
  [true,decide (coeff<0)] ++ word coeff.natAbs ++ word xs.length ++
    xs.flatMap (fun v => word (Fintype.equivFin V v).val)
def polyBits [Fintype V] (p : Poly V) : List Bool :=
  p.support.toList.flatMap (termBits p) ++ [false]
def expandedBits [Fintype V] (T : Tape V) : List Bool :=
  word T.length ++ tapeBits T ++ T.reverse.flatMap (fun e => polyBits e.2)

def termBound (k b v : ℕ) := 8+2*b+2*k+k*(2*v+3)
theorem poly_bits_le [Fintype V] (p : Poly V) (deg : p.totalDegree ≤ k) (ht : Height p (2^b)) :
    (polyBits p).length ≤ 1+(Fintype.card V+1)^k*termBound k b (Fintype.card V) := by
  have each (m : V →₀ ℕ) (mem : m ∈ p.support.toList) :
      (termBits p m).length ≤ termBound k b (Fintype.card V) := by
    have len : m.toMultiset.toList.length ≤ k := by
      rw [Multiset.length_toList,Finsupp.card_toMultiset]
      exact (MvPolynomial.le_totalDegree (by simpa using mem : m ∈ p.support)).trans deg
    have cb : (p.coeff m).natAbs.log2 ≤ b := by simpa using logMono (ht m)
    have vb := flat_bound m.toMultiset.toList (fun v => word (Fintype.equivFin V v).val)
      (2*Fintype.card V+3) (by
        intro v _; rw [word_length]
        have := Nat.log2_le_self (Fintype.equivFin V v).val; have := (Fintype.equivFin V v).isLt; omega)
    have e := Nat.mul_le_mul_right (2*Fintype.card V+3) len
    have := Nat.log2_le_self m.toMultiset.toList.length
    simp only [termBits,List.length_append,List.length_cons,List.length_nil,word_length,termBound]
    omega
  have b1 := flat_bound p.support.toList (termBits p) _ each
  simp only [Finset.length_toList] at b1
  have b2 := Nat.mul_le_mul_right (termBound k b (Fintype.card V)) (support_count p deg)
  simp only [polyBits,List.length_append,List.length_cons,List.length_nil]; omega

/-- The finite list of available premises contains exactly the direct clauses
and the Boolean bounds. The filtering step only removes unused shapes. -/
def directList {X A : Type} [Fintype X] [Fintype A] (P : Instance X (fun _ => A)) :
    List (Poly (X×A)) := by
  classical
  letI := Fintype.ofFinite P.C
  let tags := (X×A) ⊕ (X×A) ⊕ X ⊕ (X×A×A) ⊕ ((c : P.C) × Assignment A (P.scope c))
  let shape : tags → Poly (X×A) := Sum.elim (fun i => bit i.1 i.2) (Sum.elim (fun i => 1-bit i.1 i.2)
    (Sum.elim (fun x => (∑ a : A, bit x a)-1) (Sum.elim (fun i => 1-bit i.1 i.2.1-bit i.1 i.2.2)
      (fun i => ((P.scope i.1).card:Poly (X×A))-1-∑ j : P.scope i.1, bit j.val (i.2 j)))))
  exact ((Finset.univ.image shape).filter (Direct P)).toList

theorem directList_spec {X A : Type} [Fintype X] [Fintype A] (P : Instance X (fun _ => A))
    {p} : p ∈ directList P ↔ Direct P p := by
  classical
  simp only [directList,Finset.mem_toList,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,
    true_and,and_iff_right_iff_imp]
  intro h
  cases h with
  | low x a => exact ⟨.inl (x,a),rfl⟩
  | high x a => exact ⟨.inr (.inl (x,a)),rfl⟩
  | alo x => exact ⟨.inr (.inr (.inl x)),rfl⟩
  | amo x a b _ => exact ⟨.inr (.inr (.inr (.inl (x,a,b)))),rfl⟩
  | forbid c t _ => exact ⟨.inr (.inr (.inr (.inr ⟨c,t⟩))),rfl⟩

/-- Polynomial bound for the actual self-delimiting bit string, including all
expanded intermediate inequalities. Its variable is vertices plus premise count. -/
def bitPolynomial (q k : ℕ) : Polynomial ℕ :=
  let N := Polynomial.X (R := ℕ)
  let E := proofPolynomial q k+2
  let V := N*Polynomial.C q
  let B := Polynomial.C (2*k+q+5) + E
  let K := Polynomial.C k
  2*E+3 + E*(14+4*(N+E+V)) + E*(1+(V+1)^k*(8+2*B+2*K+K*(2*V+3)))

theorem certified_refutation {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (P : Instance X (fun _ => A)) (hk : 1 ≤ k) (ar : P.Arity k)
    (bad : ¬ Paper.acceptsDefinition4 P k) :
    let F := directList P
    let N := Fintype.card X + F.length
    let b := (proofPolynomial (Fintype.card A) k).eval (Fintype.card X)+2
    ∃ (T : Tape (X×A)) (cost : ℕ), Checked k F T cost ∧ lineAt T 0 = some (-1) ∧
      cost ≤ b ∧ T.length ≤ b ∧ (expandedBits T).length ≤ (bitPolynomial (Fintype.card A) k).eval N ∧
      ∀ p ∈ T.map Prod.snd, p.totalDegree ≤ k ∧ Height p (2^(2*k+Fintype.card A+5+b)) := by
  classical
  let F := directList P
  let n := Fintype.card X
  let q := Fintype.card A
  let N := n+F.length
  let B := 2*k+q+5
  let budget := (proofPolynomial q k).eval n
  let E := (proofPolynomial q k).eval N+2
  have h := reject_refutation P bad
  obtain ⟨T0,b0,ok,bound,last,_⟩ := h.flatten F [] 0 .nil
    (fun _ hp => Or.inl ((directList_spec P).mpr hp))
  obtain ⟨j,hj⟩ := lookup_mem.mp last
  let T : Tape (X×A) := (.scale j 1,-1)::T0
  have checked : Checked k F T (b0+2) := by
    simpa [T,Instruction.charge] using Checked.push ok (Valid.scale 1 hj)
  have bb : b0+2 ≤ budget+2 := by dsimp [budget,q,n]; omega
  have embed : budget+2 ≤ E := by
    dsimp [budget,E]; rw [eval_proofPolynomial,eval_proofPolynomial]
    dsimp [stepBound,deletionBudget,cutBudget,cellsBound,N]; gcongr <;> omega
  have be := bb.trans embed
  have ax (p) (hp : p ∈ F) : p.totalDegree ≤ k ∧ Height p (2^B) := by
    have a := direct_metrics ar ((directList_spec _).mp hp)
    exact ⟨a.1.trans hk, a.2.mono B.lt_two_pow_self.le⟩
  have met := checked.metrics ax
  refine ⟨T,b0+2,checked,rfl,bb,checked.length_le.trans bb,?_,fun p hp =>
    ⟨(met p hp).1,(met p hp).2.mono (Nat.pow_le_pow_right (by decide) (by change B+_ ≤ B+_; omega))⟩⟩
  have varbound : Fintype.card (X×A) ≤ N*q := by rw [Fintype.card_prod]; dsimp [N,n,q]; gcongr; omega
  let L := 1+(N*q+1)^k*termBound k (B+E) (N*q)
  have pol := flat_bound T.reverse (fun e => polyBits e.2) L (by
    intro e he
    have mem : e.2 ∈ T.map Prod.snd := List.mem_map.mpr ⟨e,by simpa using he,rfl⟩
    have d := met e.2 mem
    apply (poly_bits_le _ d.1 d.2).trans
    dsimp [L,termBound]; gcongr)
  simp only [List.length_reverse] at pol
  have line := checked.length_le.trans be
  have tape := checked.bits_bound
  have tapeB : (tapeBits T).length ≤ E*(14+4*(N+E+N*q)) := by
    apply tape.trans; gcongr; dsimp [N]; omega
  have hdr : (word T.length).length ≤ 2*E+3 := by
    rw [word_length]; have := Nat.log2_le_self T.length; omega
  have ann := pol.trans (Nat.mul_le_mul_right L line)
  change (expandedBits T).length ≤ (bitPolynomial q k).eval N
  simp only [expandedBits,List.length_append]
  calc
    _ ≤ (2*E+3)+E*(14+4*(N+E+N*q))+E*L := Nat.add_le_add (Nat.add_le_add hdr tapeB) ann
    _ = _ := by simp [bitPolynomial,L,termBound,E,B,Polynomial.eval_natCast]

/-- Main theorem. Bound and width precede the quantifier over all input instances. -/
theorem wnu_onehot_bit_refutations (σ : Question13.Relational.Signature)
    (A : Type) [Fintype A] [DecidableEq A] (B : Question13.Relational.Structure σ A)
    (wnu : ∃ s w, Question13.Relational.OneException (s := s) w ∧
      Question13.Relational.PreservesTemplate B w) :
    ∃ k : ℕ, 1 ≤ k ∧ Question13.Relational.bound σ ≤ k ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (I : Question13.Relational.Structure σ X),
      (¬∃ f, Question13.Relational.Hom I B f) →
      let F := directList (Question13.Relational.toInstance I B)
      let b := (proofPolynomial (Fintype.card A) k).eval (Fintype.card X)+2
      ∃ (T : Tape (X×A)) (cost : ℕ), Checked k F T cost ∧ lineAt T 0 = some (-1) ∧
        cost ≤ b ∧ T.length ≤ b ∧
        (expandedBits T).length ≤ (bitPolynomial (Fintype.card A) k).eval (Fintype.card X+F.length) ∧
        ∀ p ∈ T.map Prod.snd, p.totalDegree ≤ k ∧ Height p (2^(2*k+Fintype.card A+5+b)) := by
  obtain ⟨k,hk,ar,decides⟩ := Question13.Relational.question13 σ A B wnu
  refine ⟨k,hk,ar,fun X _ _ I bad => certified_refutation _ hk (fun c => ?_) (fun yes => bad ((decides X I).mpr yes))⟩
  exact (Question13.Relational.arity I B c).trans ar

#print axioms wnu_onehot_bit_refutations
#print axioms Valid.unique
#print axioms CP.sound
end CohProof
