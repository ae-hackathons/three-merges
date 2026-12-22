import FourMerges.Room
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p : ℕ}

theorem jointRoom (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (mixed : (p=z ∧ q≠z) ∨ (q=z ∧ p≠z))
    (ha : Special s n x y A) (co : Color (input n s) B b c)
    (sp : Spaced (input n s) B) (br : Branch x y z p q b c)
    (safe : x≠y → Shield s x y (A ∪ B)) :
    A.card+B.card ≤ 2*G.card+H.card := by
  let g := bundle tr
  by_cases ne : x=y
  case neg => exact roomDistinct g ne ha co sp br.2.2.1 (safe ne)
  subst y
  have fl := br.2.2.1
  have m := regularM g co sp fl
  have cap : B.card ≤ 2*H.card := m.trans (min_le_left ..)
  have := tr.fx
  unfold Branch Hit Flip at br
  rcases mixed with ⟨h,k⟩|⟨h,k⟩
  · have qx : q≠x := by omega
    subst p
    have := roomSelf g ha tr.second.choice.pair qx k
    omega
  have e : b=x := by omega
  have cn : c≠x := by omega
  have cz : c≠z := by omega
  subst b
  rcases split_pair g.toRun.step co sp fl with ⟨no,_⟩|⟨_,tw⟩
  · exact (no rfl).elim
  have := twice g ha
  suffices B.card ≤ 2*G.card+H.card-A.card by omega
  apply divide tw
  intro L V a l h' _
  have := roomSelf g ha h' cn cz
  have := g.tail.cap _ _ _ a l
  omega

def LargeGroup (n : ℕ) (s : ℕ → ℕ) (x y z p q : ℕ) (U : Cuts) :=
  Special s n x y U ∨ ∃ i j, Color (input n s) U i j ∧ Branch x y z p q i j

theorem grouped (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (mixed : (p=z ∧ q≠z) ∨ (q=z ∧ p≠z))
    (st : Stack n s (H.card+J.card) (LargeGroup n s x y z p q) A r) :
    ∃ U V : Cuts, A=U ∪ V ∧ Disjoint U V ∧ Special s n x y U ∧
      (V=∅ ∨ ∃ l m, Color (input n s) V l m ∧ Spaced (input n s) V ∧ Branch x y z p q l m) := by
  have no : ¬Open x y z p q := by unfold Open;omega
  induction st with
  | nil => exact ⟨∅,∅,by simp,by simp,by simp [Special],.inl rfl⟩
  | @add S L P _ _ t sub tag big ih =>
    obtain ⟨U,V,rfl,ds,h,k⟩ := ih
    have a : U ⊆ P := subset_union_left.trans sub
    have b : V ⊆ P := subset_union_right.trans sub
    have d : Disjoint U S := disjoint_left.mpr (fun i hi hj => (t.live i hj).2 (a hi))
    have e : Disjoint S V := disjoint_left.mpr (fun i hi hj => (t.live i hi).2 (b hj))
    rcases tag with sp|⟨l,m,co,br⟩
    · exact ⟨U ∪ S,V,by ac_rfl,disjoint_union_left.mpr ⟨ds,e⟩,combine h sp,k⟩
    refine ⟨U,V ∪ S,by ac_rfl,disjoint_union_right.mpr ⟨ds,d⟩,h,.inr ⟨l,m,?_,?_,br⟩⟩
    · rcases k with rfl|⟨r,j,c,_,f⟩
      · simpa using co
      obtain ⟨rfl,rfl⟩ := branchUnique no br f tr.fx tr.fy
      exact fun i hi => (mem_union.mp hi).elim (c i) (co i)
    rcases k with rfl|⟨r,j,c,sp,f⟩
    · simpa using t.round.space
    obtain ⟨rfl,rfl⟩ := branchUnique no br f tr.fx tr.fy
    have full : Color (input n s) (V ∪ S) l m := fun i hi => (mem_union.mp hi).elim (c i) (co i)
    by_cases same : l=m
    case neg => exact sepcol full same
    subst m
    have thin : Sparse V := fun _ hi _ hj lt => gap sp hi hj lt
    have all := join_thin thin t.round.thin
      (noRepeat (bundle tr) br.2.2.1 t b co c (by omega)) (Subset.refl _)
    exact fun i hi j hj lt => interval (full j hj).1 (all i hi j hj lt)
end BPE.Four
