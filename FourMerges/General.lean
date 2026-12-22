import FourMerges.Groups
namespace BPE.Four
open Finset
variable {A B C F G H J P Q : Cuts} {n x y z p q Z b c d u v R e : ℕ} {s : ℕ → ℕ}
def M (b c d : ℕ) := min (2*b) (b + D c d)

theorem forkM (g : FourRun n s G x y z p q Z b c d) {i j : ℕ}
    (f : Fork u v i j)
    (tw : Twin (after n s G z) A u v i j) : A.card ≤ M b c d := by
  have fresh {S : Cuts} {a l} (h : Color (after n s G z) S a l)
      (sp : Spaced (after n s G z) S) (k : ¬Flip p q a l) : S.card ≤ D c d := by
    by_cases ne : S.Nonempty
    · obtain ⟨t,ht⟩ := ne
      obtain ⟨⟨hn,_⟩,le,ri⟩ := h t ht
      apply good g.step2 g.last h sp k
      rw [←le,←ri]
      have := g.diff
      have := g.new2 t (by omega)
      have := g.new2 (t+1) (by omega)
      simp only [after]
      split <;> split <;> omega
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp
  apply divide tw
  intro U V ha sa hb sb
  have := g.tail.cap _ _ _ ha sa
  have := g.tail.cap _ _ _ hb sb
  unfold M
  by_cases h : Flip p q u v
  · have k : ¬Flip p q i j := by unfold Flip at *; unfold Fork at f; omega
    have := fresh hb sb k
    omega
  · have := fresh ha sa h
    omega

theorem basicPay (g : FourRun n s G x y z p q Z b c d) : Pay n s G x y z b c (M b c d) :=
  ⟨g.toRun, fun f _ _ _ _ _ tw => forkM g f tw⟩

theorem regularM (g : FourRun n s G x y z p q Z b c d) (col : Color (input n s) A u v)
    (sp : Spaced (input n s) A) (k : ¬Flip x y u v) : A.card ≤ M b c d := by
  by_cases h : A.Nonempty
  · obtain ⟨i,hi⟩ := h
    have hn : i < n := (col i hi).1
    have a : s i = u := (col i hi).2.1
    have r : s (i+1) = v := (col i hi).2.2
    have l : u ≠ z := a ▸ g.fresh i (by omega)
    have m : v ≠ z := r ▸ g.fresh (i+1) (by omega)
    rcases split_pair g.toRun.step col sp k with ⟨_,tw⟩|⟨_,tw⟩
    · exact forkM g ⟨.inl rfl,.inr m⟩ tw
    · exact forkM g ⟨.inr rfl,.inl l⟩ tw
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

theorem specialOf (h : Color (input n s) A u v) (f : Flip x y u v) : Special s n x y A := by
  intro i hi
  have a : s i = u := (h i hi).2.1
  have r : s (i+1) = v := (h i hi).2.2
  exact ⟨(h i hi).1,by rw [a,r]; exact f⟩

theorem basicSort (g : FourRun n s G x y z p q Z b c d)
    (t : Tile n s P A) (big : M b c d < A.card) : Special s n x y A := by
  obtain ⟨u,v,col⟩ := t.round.color
  by_cases f : Flip x y u v
  · exact specialOf col f
  · exact (Nat.not_le_of_gt big (regularM g col t.round.space f)).elim

def Hit (p q u v : ℕ) := u=q ∨ v=p ∨ (u=p ∧ v=q)

theorem forkHit (g : FourRun n s G x y z p q Z b c d) {i j : ℕ}
    (tw : Twin (after n s G z) A u v i j) (big : b+c < A.card) :
    Hit p q u v ∧ Hit p q i j := by
  have safe {S : Cuts} {a l} (h : Color (after n s G z) S a l)
      (sp : Spaced (after n s G z) S) (k : ¬Hit p q a l) : S.card ≤ c := by
    unfold Hit at k
    obtain ⟨co,ss⟩ := still g.step2 h sp (by omega) (by omega) (by omega)
    exact g.last.cap _ _ _ co ss
  by_contra bad
  apply Nat.not_le_of_gt big
  apply divide tw
  intro U V ha sa hb sb
  have := g.tail.cap _ _ _ ha sa
  have := g.tail.cap _ _ _ hb sb
  by_cases m : Hit p q u v
  · have := safe hb sb (fun e => bad ⟨m,e⟩); omega
  · have := safe ha sa m; omega

def Open (x y z p q : ℕ) := p ≠ x ∧ q ≠ y ∧ p ≠ z ∧ q ≠ z

theorem openPay (g : FourRun n s G x y z p q Z b c d) (o : Open x y z p q) :
    Pay n s G x y z b c (b+c) := by
  refine ⟨g.toRun,?_⟩
  intro u v i j A f hu hv hi hj _ tw
  by_contra! big
  obtain ⟨l,r⟩ := forkHit g tw big
  unfold Hit at l r
  unfold Open at o
  unfold Fork at f
  omega

def Branch (x y z p q u v : ℕ) :=
    u ≠ z ∧ v ≠ z ∧ ¬Flip x y u v ∧
    ((u = y ∧ Hit p q u v ∧ Hit p q z v) ∨ (v = x ∧ Hit p q u v ∧ Hit p q u z))

theorem classifyBig (g : FourRun n s G x y z p q Z b c d) (t : Tile n s P A)
    (big : b+c < A.card) : Special s n x y A ∨
    ∃ u v, Color (input n s) A u v ∧ Branch x y z p q u v := by
  obtain ⟨u,v,col⟩ := t.round.color
  by_cases k : Flip x y u v
  · exact .inl (specialOf col k)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have hn : i < n := (col i hi).1
  have a : s i = u := (col i hi).2.1
  have r : s (i+1) = v := (col i hi).2.2
  have l : u ≠ z := a ▸ g.fresh i (by omega)
  have m : v ≠ z := r ▸ g.fresh (i+1) (by omega)
  refine .inr ⟨u,v,col,l,m,k,?_⟩
  by_cases h : u ≠ y ∧ v ≠ x
  · obtain ⟨ca,sa⟩ := still g.toRun.step col t.round.space h.1 h.2 (by unfold Flip at k; omega)
    have := g.tail.cap _ _ _ ca sa
    omega
  rcases split_pair g.toRun.step col t.round.space k with ⟨no,tw⟩|⟨no,tw⟩
  · exact .inr ⟨by omega,forkHit g tw big⟩
  · exact .inl ⟨by omega,forkHit g tw big⟩

theorem branchOpen (o : Open x y z p q) (h : Branch x y z p q u v) :
    (u=y ∧ v=p) ∨ (u=q ∧ v=x) := by
  unfold Open at o
  unfold Branch Hit at h
  omega

theorem branchUnique {i j : ℕ} (o : ¬Open x y z p q)
    (h : Branch x y z p q u v) (k : Branch x y z p q i j)
    (fx : x ≠ z) (fy : y ≠ z) : u=i ∧ v=j := by
  have aux {a b} (m : Branch x y z p q a b) :
      (a=y ∧ b≠x ∧ (b=p ∨ (p=z ∧ b=q ∧ q=y))) ∨
      (b=x ∧ a≠y ∧ (a=q ∨ (q=z ∧ a=p ∧ p=x))) := by
    obtain ⟨h1,h2,h3,l⟩ := m
    have no : a≠y ∨ b≠x := by unfold Flip at h3; omega
    rcases l with ⟨w,r,t⟩|⟨w,r,t⟩ <;> unfold Hit at r t
    · left; omega
    · right; omega
  have a := aux h
  have b := aux k
  obtain ⟨u1,v1,_⟩ := h
  obtain ⟨i1,j1,_⟩ := k
  unfold Open at o
  omega
end BPE.Four
