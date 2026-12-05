import Refutation
noncomputable section
open MvPolynomial
namespace CohProof
variable {V : Type}
inductive Instruction (V : Type) where
  | input (i : ℕ) | zero | one | add (i j : ℕ) | scale (i d : ℕ)
  | divide (i d r : ℕ) | literal (i : ℕ) (v : V)
deriving DecidableEq
abbrev Tape (V : Type) := List (Instruction V × Poly V)
def lineAt (T : Tape V) (i : ℕ) := (T[i]?).map Prod.snd

/-- The tape is stored most recent line first. All addresses are backwards offsets. -/
inductive Valid (k : ℕ) (F : List (Poly V)) (T : Tape V) : Instruction V → Poly V → Prop where
  | input {i p} : F[i]? = some p → Valid k F T (.input i) p
  | zero : Valid k F T .zero 0
  | one : Valid k F T .one 1
  | add {i j a b} : lineAt T i = some a → lineAt T j = some b → Valid k F T (.add i j) (a+b)
  | scale {i p} (d : ℕ) : lineAt T i = some p → Valid k F T (.scale i d) (d*p)
  | divide {i : ℕ} {p : Poly V} (d r : ℕ) : r < d → lineAt T i = some (d*p+r) → Valid k F T (.divide i d r) p
  | literal {i p} (v : V) : lineAt T i = some p → (p*X v).totalDegree ≤ k →
      Valid k F T (.literal i v) (p*X v)

def Instruction.charge : Instruction V → ℕ
  | .scale _ d => d.log2+2
  | .divide _ d _ => 2*(d.log2+2)
  | _ => 1

inductive Checked (k : ℕ) (F : List (Poly V)) : Tape V → ℕ → Prop where
  | nil : Checked k F [] 0
  | push {T b i p} : Checked k F T b → Valid k F T i p →
      Checked k F ((i,p)::T) (b+i.charge)

theorem Checked.length_le {k F T b} (h : Checked (V := V) k F T b) : T.length ≤ b := by
  induction h with
  | nil => simp
  | @push T b i p _ valid ih => cases i <;> simp [Instruction.charge] <;> omega

theorem Valid.unique {k F T c p q} (a : Valid (V := V) k F T c p) (b : Valid k F T c q) : p = q := by
  cases a <;> cases b <;> try (congr 1 <;> grind)
  rename_i idx d r h1 e1 h2 e2
  have eq := Option.some.inj (e1.symm.trans e2)
  have dd : (d : Poly V) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  exact mul_left_cancel₀ dd (add_right_cancel eq)

theorem lookup_mem {T : Tape V} {p : Poly V} :
    p ∈ T.map Prod.snd ↔ ∃ i, lineAt T i = some p := by
  simp [lineAt, ← List.getElem?_map, List.mem_iff_getElem?]

theorem CP.flatten {k G n p} (h : CP (V := V) k G n p) (F : List (Poly V)) :
    ∀ (T : Tape V) (b : ℕ), Checked k F T b →
      (∀ a ∈ G, a ∈ F ∨ a ∈ T.map Prod.snd) →
      ∃ T' b', Checked k F T' b' ∧ b' ≤ b+n ∧ p ∈ T'.map Prod.snd ∧
        T.map Prod.snd ⊆ T'.map Prod.snd := by
  have push {T : Tape V} {b i p} (old : Checked k F T b) (v : Valid k F T i p) :
      ∃ T' b', Checked k F T' b' ∧ b' ≤ b+i.charge ∧ p ∈ T'.map Prod.snd ∧
        T.map Prod.snd ⊆ T'.map Prod.snd := by
    exact ⟨_,_,.push old v,le_rfl,by simp,by simp⟩
  induction h with
  | given hp =>
    intro T b old avail
    rcases avail _ hp with mem | mem
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem; exact push old (.input hi)
    · exact ⟨T,b,old,by omega,mem,fun _ h => h⟩
  | zero => intro T b old _; exact push old .zero
  | one => intro T b old _; exact push old .one
  | @add G n m p q _ _ l r =>
    intro T b old avail
    obtain ⟨T1,b1,c1,z1,p1,s1⟩ := l T b old avail
    obtain ⟨T2,b2,c2,z2,p2,s2⟩ := r T1 b1 c1 (fun x hx => (avail x hx).imp_right (fun h => s1 h))
    obtain ⟨i,hi⟩ := lookup_mem.mp (s2 p1)
    obtain ⟨j,hj⟩ := lookup_mem.mp p2
    obtain ⟨T3,b3,c3,z3,p3,s3⟩ := push c2 (.add hi hj)
    exact ⟨_,_,c3,by dsimp [Instruction.charge] at z3; omega,p3,fun _ h => s3 (s2 (s1 h))⟩
  | scale d _ ih =>
    intro T b old avail
    obtain ⟨T1,b1,c1,z1,p1,s1⟩ := ih T b old avail
    obtain ⟨i,hi⟩ := lookup_mem.mp p1
    obtain ⟨_,_,c,z,p,s⟩ := push c1 (.scale d hi)
    exact ⟨_,_,c,by dsimp [Instruction.charge] at z; omega,p,fun _ h => s (s1 h)⟩
  | round d r lt _ ih =>
    intro T b old avail
    obtain ⟨T1,b1,c1,z1,p1,s1⟩ := ih T b old avail
    obtain ⟨i,hi⟩ := lookup_mem.mp p1
    obtain ⟨_,_,c,z,p,s⟩ := push c1 (.divide d r lt hi)
    exact ⟨_,_,c,by dsimp [Instruction.charge] at z; omega,p,fun _ h => s (s1 h)⟩
  | literal v deg _ ih =>
    intro T b old avail
    obtain ⟨T1,b1,c1,z1,p1,s1⟩ := ih T b old avail
    obtain ⟨i,hi⟩ := lookup_mem.mp p1
    obtain ⟨_,_,c,z,p,s⟩ := push c1 (.literal v hi deg)
    exact ⟨_,_,c,by dsimp [Instruction.charge] at z; omega,p,fun _ h => s (s1 h)⟩
  | save _ _ l r =>
    intro T b old avail
    obtain ⟨T1,b1,c1,z1,p1,s1⟩ := l T b old avail
    obtain ⟨T2,b2,c2,z2,p2,s2⟩ := r T1 b1 c1 (by
      intro x hx; rcases hx with rfl | hx
      · exact Or.inr p1
      · exact (avail _ hx).imp_right (fun h => s1 h))
    exact ⟨_,_,c2,by omega,p2,fun _ h => s2 (s1 h)⟩
  | budget _ le ih =>
    intro T b old avail
    obtain ⟨_,_,c,z,p,s⟩ := ih T b old avail
    exact ⟨_,_,c,by omega,p,s⟩

/-- A self-delimiting binary integer. The initial unary field specifies the
length of the following little-endian binary field. -/
def word (n : ℕ) : List Bool :=
  let l := n.log2+1
  List.replicate l true ++ [false] ++ List.ofFn (fun i : Fin l => n.testBit i.val)

@[simp] theorem word_length (n : ℕ) : (word n).length = 2*n.log2+3 := by simp [word]; omega

def Instruction.bits [Fintype V] (i : Instruction V) : List Bool :=
  match i with
  | .input j => [false,false,false] ++ word j
  | .zero => [false,false,true]
  | .one => [false,true,false]
  | .add j l => [false,true,true] ++ word j ++ word l
  | .scale j d => [true,false,false] ++ word j ++ word d
  | .divide j d r => [true,false,true] ++ word j ++ word d ++ word r
  | .literal j v => [true,true,false] ++ word j ++ word (Fintype.equivFin V v).val

/-- Serialization emits instructions in chronological order. -/
def tapeBits [Fintype V] (T : Tape V) : List Bool :=
  T.reverse.flatMap (fun e => e.1.bits)

theorem lineAt_lt {T : Tape V} {i p} (h : lineAt T i = some p) : i < T.length := by
  by_contra! no; simp [lineAt, List.getElem?_eq_none no] at h

theorem Valid.bits_bound [Fintype V] {k F T i p} (ok : Valid (V := V) k F T i p) :
    i.bits.length ≤ 12+4*(F.length + T.length + Fintype.card V) + 2*i.charge := by
  cases ok with
  | @input i p hi =>
    have lt : i < F.length := by by_contra! h; simp [List.getElem?_eq_none h] at hi
    simp [Instruction.bits,Instruction.charge]; have := Nat.log2_le_self i; omega
  | zero => simp [Instruction.bits,Instruction.charge]; omega
  | one => simp [Instruction.bits,Instruction.charge]; omega
  | @add i j _ _ a b =>
    have := lineAt_lt a; have := lineAt_lt b
    simp [Instruction.bits,Instruction.charge]; have := Nat.log2_le_self i; have := Nat.log2_le_self j; omega
  | @scale i p d a =>
    have := lineAt_lt a
    simp [Instruction.bits,Instruction.charge]; have := Nat.log2_le_self i; omega
  | @divide i p d r lt a =>
    have := lineAt_lt a; have := logMono lt.le
    simp [Instruction.bits,Instruction.charge]; have := Nat.log2_le_self i; omega
  | @literal i p v a _ =>
    have := lineAt_lt a; have h := (Fintype.equivFin V v).isLt
    simp [Instruction.bits,Instruction.charge]; have := Nat.log2_le_self i
    have := Nat.log2_le_self (Fintype.equivFin V v).val; omega

theorem Checked.bits_bound [Fintype V] {k F T b} (ok : Checked (V := V) k F T b) :
    (tapeBits T).length ≤ b*(14+4*(F.length+b+Fintype.card V)) := by
  induction ok with
  | nil => simp [tapeBits]
  | @push T b i p old v ih =>
    have grow : 1 ≤ i.charge := by cases i <;> simp [Instruction.charge] <;> omega
    have len := old.length_le
    have step := v.bits_bound
    have wid : b*(14+4*(F.length+b+Fintype.card V)) ≤
        b*(14+4*(F.length+(b+i.charge)+Fintype.card V)) := by gcongr <;> omega
    have newLine : 12+4*(F.length+T.length+Fintype.card V)+2*i.charge ≤
        i.charge*(14+4*(F.length+(b+i.charge)+Fintype.card V)) := by
      nlinarith [Nat.mul_le_mul_right (12+4*(F.length+b+Fintype.card V)) grow]
    change _ ≤ _
    simp only [tapeBits,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append] at ih ⊢
    rw [Nat.add_mul]; omega
end CohProof
