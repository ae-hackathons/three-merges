import FourMerges.Narrow
import FourMerges.Short
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem RRun.ordinary (g : RRun n s G x z q Z b c d)
    (act : Active x z q Z v) (a : Color (input n s) A v x) :
    A.card ≤ min G.card (L3 b c d) := by
  have sp := sepcol a act.1
  unfold Active at act
  refine le_min (g.cap _ _ _ a sp) ?_
  rcases split_pair g.toRun.step a sp (by unfold Flip;omega) with ⟨_,tw⟩|⟨no,_⟩
  · exact g.fan (by omega) tw
  · exact (no rfl).elim

theorem RRun.pairLimit (g : RRun n s G x z q Z b c d)
    (act : Active x z q Z v) (hr : D c d ≤ r) :
    Limit n s r (fun A => Color (input n s) A x q ∨ (Active x z q Z v ∧ Color (input n s) A v x))
      (max (min G.card (b+c)-r) (b+(c+D c d)-2*r)) := by
  intro A e w
  have a : ∀ i ∈ A, i<n ∧ Mix s x q v i := by
    induction w with
    | nil => simp
    | add _ _ _ tag _ ih =>
      intro i hi
      rcases mem_union.mp hi with m|m
      · exact ih _ m
      rcases tag with co|⟨_,co⟩
      · exact ⟨(co _ m).1,.inl (co _ m).2⟩
      · exact ⟨(co _ m).1,.inr (co _ m).2⟩
  have gap : Independent s x q A := by
    clear a
    induction w with
    | nil => simp [Independent]
    | add _ t sub _ big ih => exact g.extend t ih sub (by omega)
  have ex := g.ext.1
  unfold Active at act
  have inner : Inner n s x A := by
    intro S sub col k h
    have := (a _ (sub h)).2
    have p : s k=x := (col _ h).2.1
    have j : s (k+1)=x := (col _ h).2.2
    unfold Mix at this;omega
  have free (i) (hi : i∈A) : i∉G ∧ (v=x → Prev G i → i-1∈A) := by
    refine ⟨fun m => ?_,by omega⟩
    have := (a _ hi).2
    have p : s i=x := (g.chosen _ m).2.1
    have j : s (i+1)=x := (g.chosen _ m).2.2
    unfold Mix at this;omega
  have cost := g.unpaid act.2.2.1 act.2.1 gap a inner (Subset.refl _) free
  rw [ite_eq_right act.1] at cost
  cases w with
  | nil => omega
  | add w t sub tag big =>
    rw [sumcard t sub] at cost
    rcases w.count with ⟨eq,zero⟩|⟨_,l⟩|⟨_,l⟩|l
    · rcases tag with h|⟨v',h⟩
      · have := g.vcap h; omega
      · have := g.ordinary v' h; unfold L3 at this; omega
    · omega
    · omega
    · omega

theorem RRun.bigTotal (g : RRun n s G x z q Z b c d)
    (A₁ : Tile n s ∅ A) (A₂ : Tile n s A B) (A₃ : Tile n s (A ∪ B) C)
    (A₄ : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 4*G.card := by
  have := A₁.round.third g.toRun
  have := A₂.round.third g.toRun
  have := A₃.round.third g.toRun
  have := A₄.round.third g.toRun
  omega

theorem RRun.few (g : RRun n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (small : let S := S3 b c d
      ¬(S < A.card ∧ S < B.card ∧ S < C.card ∧ S < F.card)) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+b+c+d) := by
  have first : Limit n s (b+c) (Special s n x x) (G.card-(b+c)) :=
    fun w => Stack.first g.allow (min_le_left ..) w
  have cl {P S : Cuts} (a : Tile n s P S) (h : b+c<S.card) :
      Special s n x x S ∨ Color (input n s) S q x := by
    rcases g.sort st cap a ((min_le_left ..).trans_lt h) with e|e|e|⟨k,e⟩
    · exact .inl e
    · exact .inr e
    · have := g.vcap e;omega
    · have := g.ordinary k e;unfold L3 at this;omega
  have est := account (splitLimit first (colorLimit g.qcap))
    t1 t2 t3 t4 (cl t1) (cl t2) (cl t3) (cl t4)
  have a := g.bigTotal t1 t2 t3 t4
  have e := shortArith small (t1.round.third g.toRun) (t2.round.third g.toRun)
    (t3.round.third g.toRun) (t4.round.third g.toRun)
  have m : A.card+B.card+C.card+F.card ≤ 3*(b+c)+min (b+c) (S3 b c d)+
      ((G.card-(b+c))+(min G.card (2*b)-(b+c))) :=
    est.trans (Nat.add_le_add (clip small) le_rfl)
  clear est small
  have := g.mono
  unfold S3 at e m
  omega

theorem RRun.crowded (g : RRun n s G x z q Z b c d)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (k : A.card+B.card+C.card+F.card=(A ∪ B ∪ C ∪ F).card)
    (bad : ¬Inner n s x (A ∪ B ∪ C ∪ F)) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+b+c+d) := by
  unfold Inner at bad
  push Not at bad
  obtain ⟨T,sub,col,no⟩ := bad
  let M := A ∪ B ∪ C ∪ F
  let U := M.filter (fun i => s i=x ∧ s (i+1)=x)
  have su : T ⊆ U := fun i hi => mem_filter.mpr ⟨sub hi,(col i hi).2⟩
  have no' : ¬Short U := fun h => no (fun _ a b c d => h _ (su a) (su b) (su c) (su d))
  have lim (i) (hi : i ∈ M) : i<n := by
    rcases mem_union.mp hi with e|e
    · rcases mem_union.mp e with e|e
      · rcases mem_union.mp e with e|e
        · exact (t1.live _ e).1
        · exact (t2.live _ e).1
      · exact (t3.live _ e).1
    · exact (t4.live _ e).1
  have spec : Special s n x x U := fun _ hi => ⟨lim _ (mem_filter.mp hi).1,.inl (mem_filter.mp hi).2⟩
  have each {P L : Cuts} (a : Tile n s P L) (l : L ⊆ M) :
      L ⊆ U ∨ ((∀ i∈U, i∉L) ∧ L.card≤2*b) := by
    obtain ⟨i,j,co⟩ := a.round.color
    by_cases h : Flip x x i j
    · exact .inl (fun _ hi => mem_filter.mpr ⟨l hi,((specialOf co h) _ hi).2.elim id id⟩)
    refine .inr ⟨?_,(regularM g.toFourRun co a.round.space h).trans (min_le_left ..)⟩
    intro k hk a'
    have p : s k=i := (co _ a').2.1
    have q : s (k+1)=j := (co _ a').2.2
    have r := (mem_filter.mp hk).2
    exact h (.inl ⟨p.symm.trans r.1,q.symm.trans r.2⟩)
  have m := onlyOne (b:=2*b) t1 t2 t3 t4 (filter_subset ..) no' (by
    intro L l
    rcases l with rfl|rfl|rfl|rfl
    · exact each t1 (subset_union_left.trans (subset_union_left.trans subset_union_left))
    · exact each t2 (subset_union_right.trans (subset_union_left.trans subset_union_left))
    · exact each t3 (subset_union_right.trans subset_union_left)
    · exact each t4 subset_union_right)
  change (A ∪ B ∪ C ∪ F).card ≤ U.card+2*b at m
  have := twice g.toFourRun spec
  have e := self4 g.allow spec
  have big := g.bigTotal t1 t2 t3 t4
  unfold L3 D at e
  omega
end BPE.Four
