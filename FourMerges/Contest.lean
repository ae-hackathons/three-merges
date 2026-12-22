import FourMerges.Universal
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


-- Competitor rules can be examined in any order while retaining their time order.
def Rule (n : ℕ) (s : ℕ → ℕ) (A : Cuts) := ∃ P, Tile n s P A
def Earlier (n : ℕ) (s : ℕ → ℕ) (A B : Cuts) := ∃ P, Tile n s P B ∧ A ⊆ P
def Linked (n : ℕ) (s : ℕ → ℕ) (A B : Cuts) := Earlier n s A B ∨ Earlier n s B A
structure Contest (n : ℕ) (s : ℕ → ℕ) (A B C F : Cuts) : Prop where
  a : Rule n s A
  b : Rule n s B
  c : Rule n s C
  f : Rule n s F
  ab : Linked n s A B
  ac : Linked n s A C
  af : Linked n s A F
  bc : Linked n s B C
  bf : Linked n s B F
  cf : Linked n s C F

theorem contest (t1 : Tile n s ∅ A) (t2 : Tile n s A B)
    (t3 : Tile n s (A ∪ B) C) (t4 : Tile n s (A ∪ B ∪ C) F) : Contest n s A B C F :=
  ⟨⟨_,t1⟩,⟨_,t2⟩,⟨_,t3⟩,⟨_,t4⟩,.inl ⟨_,t2,Subset.refl _⟩,.inl ⟨_,t3,subset_union_left⟩,
    .inl ⟨_,t4,subset_union_left.trans subset_union_left⟩,.inl ⟨_,t3,subset_union_right⟩,
    .inl ⟨_,t4,subset_union_right.trans subset_union_left⟩,.inl ⟨_,t4,subset_union_right⟩⟩
theorem Contest.swap (g : Contest n s A B C F) : Contest n s B A C F :=
  ⟨g.b,g.a,g.c,g.f,Or.symm g.ab,g.bc,g.bf,g.ac,g.af,g.cf⟩
theorem Contest.mid (g : Contest n s A B C F) : Contest n s A C B F :=
  ⟨g.a,g.c,g.b,g.f,g.ac,g.ab,g.af,Or.symm g.bc,g.cf,g.bf⟩
theorem Contest.last (g : Contest n s A B C F) : Contest n s A B F C :=
  ⟨g.a,g.b,g.f,g.c,g.ab,g.af,g.ac,g.bf,g.bc,Or.symm g.cf⟩

theorem Linked.sep (a : Linked n s A B) : Disjoint A B := by
  rcases a with ⟨_,t,h⟩|⟨_,t,h⟩
  · exact disjoint_left.mpr (fun i l r => (t.live i r).2 (h l))
  exact disjoint_left.mpr (fun i l r => (t.live i l).2 (h r))

theorem Contest.count (g : Contest n s A B C F) :
    (A ∪ B ∪ C ∪ F).card=A.card+B.card+C.card+F.card := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨g.af.sep,g.bf.sep⟩,g.cf.sep⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨g.ac.sep,g.bc.sep⟩),
    card_union_of_disjoint g.ab.sep]

structure Loss (a b c d : ℕ) (A B C F : Cuts) : Prop where
  bad : 16*(a+b+c+d)<9*(A.card+B.card+C.card+F.card)
  small : A.card+B.card+C.card+F.card≤a+6*b
  basic : A.card+B.card+C.card+F.card≤a+3*M b c d
  one : A.card≤a
  two : B.card≤a
  three : C.card≤a
  four : F.card≤a

theorem loss (g : FourRun n s G x y z p q Z b c d)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (bad : 16*(G.card+b+c+d)<9*(A.card+B.card+C.card+F.card)) :
    Loss G.card b c d A B C F := by
  have a := t1.round.third g.toRun
  have v := t2.round.third g.toRun
  have h := t3.round.third g.toRun
  have e := t4.round.third g.toRun
  have l : Limit n s (M b c d) (Special s n x y) (G.card-M b c d) :=
    fun w => Stack.first (basicPay g) le_rfl w
  have est := total l (basicSort g) t1 t2 t3 t4
  have m : M b c d≤2*b := min_le_left ..
  exact ⟨bad,by omega,by omega,a,v,h,e⟩

variable {a : ℕ}
theorem Loss.swap (g : Loss a b c d A B C F) : Loss a b c d B A C F := by
  obtain ⟨l,k,p,i,j,m,n⟩ := g; exact ⟨by omega,by omega,by omega,j,i,m,n⟩
theorem Loss.mid (g : Loss a b c d A B C F) : Loss a b c d A C B F := by
  obtain ⟨l,k,p,i,j,m,n⟩ := g; exact ⟨by omega,by omega,by omega,i,m,j,n⟩
theorem Loss.last (g : Loss a b c d A B C F) : Loss a b c d A B F C := by
  obtain ⟨l,k,p,i,j,m,n⟩ := g; exact ⟨by omega,by omega,by omega,i,j,n,m⟩

theorem Loss.strong (g : Loss a b c d A B C F) :
    2*a + D c d + max b (D c d) < A.card+B.card+C.card+F.card := by
  obtain ⟨l,k,p,i,j,m,n⟩ := g
  unfold M D at *
  omega

theorem Loss.pair (g : Loss a b c d A B C F) :
    D c d + max b (D c d) < A.card+B.card := by
  have := g.strong; have := g.three; have := g.four;omega

end BPE.Four
