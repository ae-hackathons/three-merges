import FourMerges.Switch
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem RRun.fan (g : RRun n s G x z q Z b c d) (rq : r ≠ q)
    (tw : Twin (after n s G z) A r x r z) :
    A.card ≤ L3 b c d := by
  have fx := g.fx
  have eq := g.ext.2
  apply divide tw
  intro U V ca sa cb sb
  have h := g.tail.cap _ _ _ ca sa
  obtain ⟨k,m⟩ := still g.step2 cb sb rq fx.symm (by omega)
  have := g.last.cap _ _ _ k m
  rcases split_pair g.step2 ca sa (by unfold Flip; omega) with ⟨_,p⟩|⟨e,_⟩
  · have := twin_bound g.last ⟨.inl rfl,.inr g.xf⟩ p
    unfold L3; omega
  · exact (e rfl).elim

theorem RRun.narrow (g : RRun n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (rq : r ≠ q) (rz : r ≠ z ∨ (v≠x ∧ v≠z ∧ v≠Z)) (rf : r ≠ Z)
    (tw : Twin (after n s G z) A r x r z)
    (big : c+2*d < A.card) : r = (if v=z ∨ v=Z then x else v) := by
  have fx := g.fx
  have xf := g.xf
  have zf := g.diff
  have eq := g.ext.2
  by_contra bad
  apply Nat.not_le_of_gt big
  apply divide tw
  intro U V ca sa cb sb
  obtain ⟨k,m⟩ := still g.step2 cb sb rq fx.symm (by omega)
  rcases split_pair g.step2 ca sa (by unfold Flip; omega) with ⟨_,p⟩|⟨e,_⟩
  · suffices U.card ≤ c+2*d-V.card ∧ V.card ≤ c+2*d by omega
    have hv := g.last.cap _ _ _ k m
    refine ⟨?_,by omega⟩
    apply divide p
    intro L R l sl h sh
    have cv := g.last.cap _ _ _ l sl
    have ch := g.last.cap _ _ _ h sh
    have rv : r ≠ v := by split at bad <;> omega
    have narrow {S : Cuts} {a : ℕ} (co : Color g.w S r a) (sp : Spaced g.w S)
        (b' : d < S.card) : a=u ∨ (r=u ∧ a=v) := by
      by_contra no
      have := stillBound st cap co sp rv (by omega) (by omega)
      omega
    by_cases a : d < L.card
    · have := narrow l sl a
      by_cases e : d < R.card
      · have := narrow h sh e; split at bad <;> omega
      by_cases e' : d < V.card
      · have := narrow k m e'; split at bad <;> omega
      omega
    by_cases e : d < R.card
    · have := narrow h sh e
      by_cases e' : d < V.card
      · have := narrow k m e'; split at bad <;> omega
      omega
    omega
  · exact (e rfl).elim
theorem RRun.pay (g : RRun n s G x z q Z b c d)
    (le : D c d ≤ r) (val : ∀ {i S}, (i=x ∨ i=z) → Twin (after n s G z) S i x i z → S.card ≤ r) : Pay n s G x x z b c r := by
  refine ⟨g.toRun,?_⟩
  intro a l m k S f ha hl hm hk orient tw
  have fx := g.fx
  have eq := g.ext.2

  by_cases e : l=z ∧ k=z
  · exact (skipTwin g.step2 g.last f tw (by omega) (by omega)).trans le
  have same : m=a := by unfold Fork at f; omega
  subst m
  rcases (show (l=x ∧ k=z) ∨ (l=z ∧ k=x) by unfold Fork at f; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact val ha tw
  · exact val ha ⟨fun i hi => ⟨(tw.1 i hi).1,(tw.1 i hi).2.symm⟩,tw.2⟩

theorem RRun.allow (g : RRun n s G x z q Z b c d) :
    Pay n s G x x z b c (L3 b c d) := by
  have eq := g.ext.2
  refine g.pay (by have := g.mono;unfold L3 D; omega) ?_
  intro i S h tw
  exact g.fan (by omega) tw

def Active (x z q Z v : ℕ) := v≠x ∧ v≠z ∧ v≠q ∧ v≠Z

theorem RRun.smallPay (g : RRun n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) (act : Active x z q Z v) :
    Pay n s G x x z b c (S3 b c d) := by
  have eq := g.ext.2
  have xf := g.xf
  have zf := g.diff
  unfold Active at act
  refine g.pay (by have := g.mono;unfold S3 D; omega) ?_
  intro i S h tw
  have iq : i≠q := by omega
  refine le_min ((g.fan iq tw).trans (min_le_left ..)) ?_
  by_contra! bad
  have e := g.narrow st cap iq (by omega) (by omega) tw bad
  split at e <;> omega

theorem RRun.vcap (g : RRun n s G x z q Z b c d) (a : Color (input n s) A x q) :
    A.card ≤ min G.card (b+c) := by
  have h := g.ext
  have := g.fx
  unfold Away at h
  have sp := sepcol a g.ext.1.symm
  refine le_min (g.cap _ _ _ a sp) ?_
  rcases split_pair g.toRun.step a sp (by unfold Flip;omega) with ⟨no,_⟩|⟨_,tw⟩
  · exact (no rfl).elim
  apply divide tw
  intro U V ca sa cb sb
  exact Nat.add_le_add (g.tail.cap _ _ _ ca sa) (stillBound g.step2 g.last.cap cb sb
    (by omega) (by omega) (by omega))

theorem RRun.qcap (g : RRun n s G x z q Z b c d) (a : Color (input n s) A q x) :
    A.card ≤ min G.card (2*b) := by
  have h := g.ext.1
  have sp := sepcol a h
  exact le_min (g.cap _ _ _ a sp)
    ((regularM g.toFourRun a sp (by unfold Flip;omega)).trans (min_le_left ..))

def TypeR (n : ℕ) (s : ℕ → ℕ) (x z q Z v : ℕ) (A : Cuts) :=
  Special s n x x A ∨ Color (input n s) A q x ∨ Color (input n s) A x q ∨
  (Active x z q Z v ∧ Color (input n s) A v x)

theorem RRun.sort (g : RRun n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (h : S3 b c d < A.card) : TypeR n s x z q Z v A := by
  obtain ⟨l,k,col⟩ := a.round.color
  have ex := g.ext
  have fx := g.fx
  have mono := g.mono
  unfold Away at ex
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have hn : i < n := (col i hi).1
  have e : s i=l := (col i hi).2.1
  have f : s (i+1)=k := (col i hi).2.2
  have lz : l≠z := e ▸ g.fresh _ (by omega)
  have kz : k≠z := f ▸ g.fresh _ (by omega)
  have lf : l≠Z := e ▸ g.new2 _ (by omega)
  have kf : k≠Z := f ▸ g.new2 _ (by omega)
  clear e f
  by_cases m : Flip x x l k
  · exact .inl (specialOf col m)
  by_cases j : l=q ∧ k=x
  · obtain ⟨rfl,rfl⟩ := j; exact .inr (.inl col)
  by_cases j' : l=x ∧ k=q
  · obtain ⟨rfl,rfl⟩ := j'; exact .inr (.inr (.inl col))
  have le : D c d ≤ S3 b c d := by unfold D S3;omega
  have g' := m
  unfold Flip at g'
  by_cases right : k=x
  · subst k
    rcases split_pair g.toRun.step col a.round.space m with ⟨_,tw⟩|⟨no,_⟩
    · have lx : l≠x := by omega
      have lq : l≠q := by omega
      have bound := (g.fan lq tw).trans (min_le_left ..)
      have big : c+2*d < A.card := by unfold S3 at h; omega
      have eq := g.narrow st cap lq (.inl lz) lf tw big
      have e : l=v := by split at eq <;> omega
      subst v
      exact .inr (.inr (.inr ⟨⟨lx,lz,lq,lf⟩,col⟩))
    · exact (no rfl).elim
  exfalso
  apply Nat.not_le_of_gt (le.trans_lt h)
  by_cases left : l=x
  · rcases split_pair g.toRun.step col a.round.space m with ⟨no,_⟩|⟨_,tw⟩
    · exact (no left).elim
    exact skipTwin g.step2 g.last ⟨.inr rfl,.inl lz⟩ tw (by omega) (by omega)
  obtain ⟨co,sp⟩ := still g.toRun.step col a.round.space left right (by omega)
  exact good g.step2 g.last co sp (by unfold Flip;omega) ⟨lf,kf⟩
end BPE.Four
