import FourMerges.Framework
namespace BPE.Four
open Finset
variable {A B G H J P Q : Cuts} {n x y z p q Z b c d u v R e : ℕ} {s : ℕ → ℕ}

/-- Track only the saving in excess of a common allowance per rule. -/
inductive Stack (n : ℕ) (s : ℕ → ℕ) (R : ℕ) (f : Cuts → Prop) : Cuts → ℕ → Prop
  | nil : Stack n s R f ∅ 0
  | add {A B P : Cuts} {e : ℕ} : Stack n s R f B e → Tile n s P A → B ⊆ P →
    f A → R < A.card → Stack n s R f (B ∪ A) (e + (A.card - R))

variable {f h : Cuts → Prop}
theorem sumcard (t : Tile n s P A) (sub : B ⊆ P) :
    (B ∪ A).card = B.card + A.card :=
  card_union_of_disjoint (disjoint_left.mpr (fun i hi hj => (t.live i hj).2 (sub hi)))

theorem Stack.special (w : Stack n s R (Special s n x y) A e) : Special s n x y A := by
  induction w with
  | nil => simp [Special]
  | add _ _ _ ha _ ih => exact combine ih ha

theorem Stack.color (w : Stack n s R (fun S => Color (input n s) S u v) A e) :
    Color (input n s) A u v := by
  induction w with
  | nil => simp [Color]
  | add _ _ _ ha _ ih => exact fun i hi => (mem_union.mp hi).elim (ih i) (ha i)

theorem Stack.mass (w : Stack n s R f A e) : e = 0 ∨ e + R ≤ A.card := by
  induction w with
  | nil => exact .inl rfl
  | add _ t sub _ big ih => right; rw [sumcard t sub]; omega

theorem Stack.count (w : Stack n s R f A e) :
    (A = ∅ ∧ e = 0) ∨ ((∃ P, Tile n s P A) ∧ e + R ≤ A.card) ∨
    (Short A ∧ e + 2*R ≤ A.card) ∨ e + 3*R ≤ A.card := by
  induction w with
  | nil => exact .inl ⟨rfl,rfl⟩
  | add w t sub _ big ih =>
    rw [sumcard t sub]
    rcases ih with ⟨eq,zero⟩|⟨⟨P,r⟩,l⟩|⟨_,l⟩|l
    · right; left; rw [eq,empty_union]; exact ⟨⟨_,t⟩,by omega⟩
    · exact .inr (.inr (.inl ⟨two_short r.round t.round sub,by omega⟩))
    · omega
    · omega

variable {T : ℕ}
theorem Stack.thin (g : Pay n s G x y z b c T) (ne : x ≠ y) (l : T ≤ R)
    (w : Stack n s R (Special s n x y) A e) : Sparse A := by
  induction w with
  | nil => simp [Sparse]
  | add w t sub h big ih =>
    exact join_thin ih t.round.thin (noadj g ne t sub h w.special (by omega)) (Subset.refl _)

theorem Stack.first (g : Pay n s G x y z b c T) (l : T ≤ R)
    (w : Stack n s R (Special s n x y) A e) : e ≤ G.card - R := by
  by_cases ne : x = y
  · subst y
    rcases w.count with ⟨_,zero⟩|⟨⟨P,t⟩,m⟩|⟨sh,m⟩|m
    · omega
    · have := t.round.third g.toRun; omega
    · have := charge4 g w.special (.inl ⟨rfl,sh⟩); omega
    · have := self4 g w.special; omega
  · rcases w.count with ⟨_,zero⟩|⟨⟨P,t⟩,m⟩|⟨sh,m⟩|m
    · omega
    · have := t.round.third g.toRun; omega
    · have := charge4 g w.special (.inr ⟨ne,w.thin g ne l⟩); omega
    · have := charge4 g w.special (.inr ⟨ne,w.thin g ne l⟩); omega

def Limit (n : ℕ) (s : ℕ → ℕ) (R : ℕ) (f : Cuts → Prop) (pay : ℕ) :=
  ∀ {A e}, Stack n s R f A e → e ≤ pay

theorem splitLimit {a b : ℕ} (l : Limit n s R f a) (r : Limit n s R h b) :
    Limit n s R (fun S => f S ∨ h S) (a+b) := by
  intro S E w
  suffices ∃ A B i j, A ⊆ S ∧ B ⊆ S ∧ Stack n s R f A i ∧ Stack n s R h B j ∧ E = i+j by
    obtain ⟨_,_,_,_,_,_,ha,hb,eq⟩ := this
    have := l ha
    have := r hb
    omega
  induction w with
  | nil => exact ⟨∅,∅,0,0,Subset.refl _,Subset.refl _,.nil,.nil,rfl⟩
  | @add A B P e _ t sub tag big ih =>
    obtain ⟨U,V,i,j,u,v,hu,hv,eq⟩ := ih
    rcases tag with m|m
    · exact ⟨_,_,_,_,union_subset_union u (Subset.refl _),v.trans subset_union_left,
        .add hu t (u.trans sub) m big,hv,by omega⟩
    · exact ⟨_,_,_,_,u.trans subset_union_left,union_subset_union v (Subset.refl _),
        hu,.add hv t (v.trans sub) m big,by omega⟩

theorem total {C F : Cuts} {a : ℕ}
    (l : Limit n s R f a) (cl : ∀ {P S}, Tile n s P S → R < S.card → f S)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 4*R+a := by
  have ext {P S : Cuts} {k : ℕ} (t : Tile n s P S)
      (prior : ∃ U e, U ⊆ P ∧ Stack n s R f U e ∧ P.card ≤ k+e) :
      ∃ V e, V ⊆ P ∪ S ∧ Stack n s R f V e ∧ (P ∪ S).card ≤ k+R+e := by
    obtain ⟨U,e,sub,st,m⟩ := prior
    rw [sumcard t (Subset.refl _)]
    by_cases b : R < S.card
    · exact ⟨_,_,union_subset_union sub (Subset.refl _),.add st t sub (cl t b) b,by omega⟩
    · exact ⟨_,_,sub.trans subset_union_left,st,by omega⟩
  have w := ext (k:=0) t1 ⟨∅,0,Subset.refl _,.nil,by simp⟩
  rw [empty_union] at w
  obtain ⟨U,e,_,st,m⟩ := ext t4 (ext t3 (ext t2 w))
  rw [sumcard t4 (Subset.refl _),sumcard t3 (Subset.refl _),sumcard t2 (Subset.refl _)] at m
  have := l st
  omega
end BPE.Four
