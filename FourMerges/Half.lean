import FourMerges.Repeat
namespace BPE.Four
open Finset
variable {A B C F G H J P Q : Cuts} {n x y z p q Z b c d u v R e : ℕ} {s : ℕ → ℕ}

theorem account {a : ℕ} {f : Cuts → Prop} (l : Limit n s R f a)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (h1 : R < A.card → f A) (h2 : R < B.card → f B)
    (h3 : R < C.card → f C) (h4 : R < F.card → f F) :
    A.card+B.card+C.card+F.card ≤ min R A.card+min R B.card+min R C.card+min R F.card+a := by
  have ext {P S : Cuts} {k : ℕ} (t : Tile n s P S) (cl : R < S.card → f S)
      (prior : ∃ U e, U ⊆ P ∧ Stack n s R f U e ∧ P.card ≤ k+e) :
      ∃ V e, V ⊆ P ∪ S ∧ Stack n s R f V e ∧ (P ∪ S).card ≤ k+min R S.card+e := by
    obtain ⟨U,e,sub,st,m⟩ := prior
    rw [sumcard t (Subset.refl _)]
    by_cases b : R < S.card
    · exact ⟨_,_,union_subset_union sub (Subset.refl _),.add st t sub (cl b) b,by omega⟩
    · exact ⟨_,_,sub.trans subset_union_left,st,by omega⟩
  have w := ext (k:=0) t1 h1 ⟨∅,0,Subset.refl _,.nil,by simp⟩
  rw [empty_union] at w
  obtain ⟨U,e,_,st,m⟩ := ext t4 h4 (ext t3 h3 (ext t2 h2 w))
  rw [sumcard t4 (Subset.refl _),sumcard t3 (Subset.refl _),sumcard t2 (Subset.refl _)] at m
  have := l st
  omega

theorem oneBranch (g : FourRun n s G x y z p q Z b c d) (o : ¬Open x y z p q)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) (l1 : b+c < A.card) (l2 : b+c < B.card)
    (l3 : b+c < C.card) (l4 : b+c < F.card) :
    A.card+B.card+C.card+F.card ≤ 3*G.card := by
  have pick : ∃ u v, ∀ i j, Branch x y z p q i j → i=u ∧ j=v := by
    by_cases h : ∃ i j, Branch x y z p q i j
    · obtain ⟨i,j,m⟩ := h
      exact ⟨i,j,fun _ _ k => branchUnique o k m g.fx g.fy⟩
    · exact ⟨0,0,fun i j k => (h ⟨i,j,k⟩).elim⟩
  obtain ⟨u,v,pick⟩ := pick
  have cl {T P : Cuts} (t : Tile n s P T) (l : b+c < T.card) (_ : 0 < T.card) :
      Special s n x y T ∨ Huge n s x y b c u v T := by
    rcases classifyBig g t l with m|⟨i,j,co,br⟩
    · exact .inl m
    obtain ⟨rfl,rfl⟩ := pick _ _ br
    exact .inr ⟨l,br.2.2.1,co⟩
  have first : Limit n s 0 (Special s n x y) (2*G.card) := by
    intro T e st
    have := twice g st.special
    have := st.mass
    omega
  have bound := account (splitLimit first (hugeLimit (u:=u) (v:=v) g)) t1 t2 t3 t4
    (cl t1 l1) (cl t2 l2) (cl t3 l3) (cl t4 l4)
  omega

theorem twoBranch (g : FourRun n s G x y z p q Z b c d) (o : Open x y z p q)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 4*(b+c) + ((G.card-(b+c))+
      ((min G.card (M b c d)-(b+c))+(min G.card (M b c d)-(b+c)))) := by
  have first : Limit n s (b+c) (Special s n x y) (G.card-(b+c)) :=
    fun w => Stack.first (openPay g o) le_rfl w
  refine total (splitLimit first (splitLimit (hugeLimit (u:=y) (v:=p) g)
    (hugeLimit (u:=q) (v:=x) g))) ?_ t1 t2 t3 t4
  intro P S t big
  rcases classifyBig g t big with m|⟨i,j,co,br⟩
  · exact .inl m
  rcases branchOpen o br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr (.inl ⟨big,br.2.2.1,co⟩)
  · exact .inr (.inr ⟨big,br.2.2.1,co⟩)

theorem half (g : FourRun n s G x y z p q Z b c d)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 2*(G.card+b+c+d) := by
  have a1 := t1.round.third g.toRun
  have a2 := t2.round.third g.toRun
  have a3 := t3.round.third g.toRun
  have a4 := t4.round.third g.toRun
  have base : Limit n s (M b c d) (Special s n x y) (G.card-M b c d) :=
    fun w => Stack.first (basicPay g) le_rfl w
  have sum := account base t1 t2 t3 t4 (basicSort g t1) (basicSort g t2)
    (basicSort g t3) (basicSort g t4)
  have bc := g.mono
  have m1 : M b c d ≤ 2*b := min_le_left _ _
  have m2 : M b c d ≤ b+c+2*d := by unfold M D; omega
  have m3 : b+c ≤ M b c d := by unfold M D; omega
  by_cases o : Open x y z p q
  · have := twoBranch g o t1 t2 t3 t4
    omega
  by_cases l : b+c < A.card ∧ b+c < B.card ∧ b+c < C.card ∧ b+c < F.card
  · have := oneBranch g o t1 t2 t3 t4 l.1 l.2.1 l.2.2.1 l.2.2.2
    omega
  · omega
end BPE.Four
