import FourMerges.Boxes
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def Touch (x y l m k : ℕ) :=
  (m=x ∧ k=y ∧ (l=x ∨ l=y)) ∨ (l=x ∧ m=y ∧ (k=x ∨ k=y)) ∨ (l=m ∧ m=k)
def Isolated (s : ℕ → ℕ) (x y : ℕ) (A : Cuts) :=
  ∀ i ∈ A, i+1 ∈ A → ¬Touch x y (s i) (s (i+1)) (s (i+2))

set_option maxHeartbeats 1000000 in
theorem Turn.touch (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) {l m k : ℕ}
    (bad : Touch x y l m k)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=m ∧ s (i+2)=k)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) :
    A.card ≤ threshold x y Z u v b c d := by
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have xf := g.xf
  have yf := g.yf
  have zf := g.diff
  have left {S : Cuts} (tw : Twin (after n s G z) S y z z z) :
      S.card ≤ threshold x y Z u v b c d := by
    have l := skipTwin g.step2 g.last ⟨.inr rfl,.inl fy⟩ tw (by omega) (by omega)
    unfold threshold; apply le_max_of_le_right
    refine le_min l ?_
    split
    · apply divide tw
      intro U V a e f p
      obtain ⟨co,sp⟩ := still g.step2 a e ne.symm fy.symm (by omega)
      obtain ⟨co',sp'⟩ := still g.step2 f p fx.symm fy.symm (by omega)
      have := stillBound st cap co sp (by omega) (by omega) (by omega)
      have := g.last.cap _ _ _ co' sp'
      omega
    · exact l
  have right {S : Cuts} (tw : Twin (after n s G z) S z x z z) :
      S.card ≤ threshold x y Z u v b c d := by
    have l := skipTwin g.step2 g.last ⟨.inl rfl,.inr fx⟩ tw (by omega) (by omega)
    unfold threshold; apply le_max_of_le_right
    refine le_min l ?_
    split
    · apply divide tw
      intro U V a e f p
      obtain ⟨co,sp⟩ := still g.step2 a e fx.symm ne (by omega)
      obtain ⟨co',sp'⟩ := still g.step2 f p fx.symm fy.symm (by omega)
      have := stillBound st cap co sp (by omega) (by omega) (by omega)
      have := g.last.cap _ _ _ co' sp'
      omega
    · exact l
  rcases bad with ⟨e1,e2,h⟩|⟨e1,e2,h⟩|⟨rfl,rfl⟩
  · subst m k
    have hit (i) (hi : i ∈ A) : i+1 ∈ G := by
      obtain ⟨a,_,e,f⟩ := copies i hi
      exact g.forced ne a e f
    have li (i) (hi : i ∈ A) : (after n s G z).live i :=
      ⟨by have := (copies i hi).1; omega, fun m => ne ((copies i hi).2.2.1.symm.trans (g.chosen i m).2.2)⟩
    rcases h with e|e <;> subst l
    · have co : Color (after n s G z) A x z := by
        intro i hi
        have no : ¬(0 < i ∧ i-1 ∈ G) := by
          rintro ⟨p,a⟩
          have h : s (i-1+1) = y := (g.chosen _ a).2.2
          rw [Nat.sub_add_cancel p] at h
          exact ne ((copies i hi).2.1.symm.trans h)
        exact ⟨li i hi,(ite_eq_right no).trans (copies i hi).2.1,ite_eq_left (hit i hi)⟩
      have sp : Spaced (after n s G z) A :=
        fun i hi j hj lt => apart g.toRun (li j hj).1 (far i hi j hj lt)
      rcases split_pair g.step2 co sp (by unfold Flip; omega) with ⟨e,_⟩|⟨_,tw⟩
      · exact (e rfl).elim
      have l := twin_bound g.last ⟨.inr rfl,.inl xf⟩ tw
      unfold threshold; apply le_max_of_le_right
      refine le_min l ?_
      split
      · apply divide tw
        intro U V a e f p
        have := g.last.cap _ _ _ a e
        have := g.last.cap _ _ _ f p
        by_cases eq : x=v
        · have := stillBound st cap f p (by omega) (by omega) (by omega); omega
        · have := stillBound st cap a e eq (by omega) (by omega); omega
      · exact l
    · apply left
      refine ⟨?_, fun i hi j hj lt _ _ => apart g.toRun (li j hj).1 (far i hi j hj lt)⟩
      intro i hi
      refine ⟨li i hi,?_⟩
      simp only [At,after,ite_eq_left (hit i hi),(copies i hi).2.1]
      split <;> simp
  · subst l m
    let I := A.image (fun i => i+1)
    have card : I.card=A.card := card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)
    have hit (i) (hi : i ∈ I) : 0<i ∧ i-1 ∈ G := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨a,e,f,_⟩ := copies p hp
      exact ⟨by omega,g.forced ne (by omega) e f⟩
    have li (i) (hi : i ∈ I) : (after n s G z).live i := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact ⟨(copies p hp).1,fun m => ne ((g.chosen _ m).2.1.symm.trans (copies p hp).2.2.1)⟩
    have sp : Spaced (after n s G z) I := by
      intro i hi j hj lt
      apply apart g.toRun (li j hj).1
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      have := far p hp q hq (by omega); omega
    rw [←card]
    rcases h with e|e <;> subst k
    · apply right
      refine ⟨?_,fun _ hi _ hj lt _ _ => sp _ hi _ hj lt⟩
      intro i hi
      refine ⟨li i hi,?_⟩
      have e : s (i+1)=x := by
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi; exact (copies p hp).2.2.2
      simp only [At,after,ite_eq_left (hit i hi),e]
      split <;> simp
    · have co : Color (after n s G z) I z y := by
        intro i hi
        have e : s (i+1)=y := by
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hi; exact (copies p hp).2.2.2
        have no : i+1 ∉ G := fun m => ne ((g.chosen _ m).2.1.symm.trans e)
        exact ⟨li i hi,ite_eq_left (hit i hi),(ite_eq_right no).trans e⟩
      rcases split_pair g.step2 co sp (by unfold Flip; omega) with ⟨_,tw⟩|⟨e,_⟩
      · have l := twin_bound g.last ⟨.inl rfl,.inr yf⟩ tw
        unfold threshold; apply le_max_of_le_right
        refine le_min l ?_
        split
        · apply divide tw
          intro U V a e f p
          have := g.last.cap _ _ _ a e
          have := g.last.cap _ _ _ f p
          by_cases eq : y=u
          · have := stillBound st cap f p (by omega) (by omega) (by omega); omega
          · have := stillBound st cap a e (by omega) eq (by omega); omega
        · exact l
      · exact (e rfl).elim
  · exact (threeSame g.toFourRun (by unfold Flip; omega) copies far).trans (le_max_left ..)

theorem Turn.extend (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (t : Tile n s P A) (old : Isolated s x y P) (large : threshold x y Z u v b c d < A.card) :
    Isolated s x y (P ∪ A) := by
  intro i hi hj bad
  have thin := t.round.thin
  obtain ⟨live,l,r,L,V,sh,sp⟩ := t
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with j|j
  · exact old i a j bad
  · have pos : 0 < l := by
      by_contra no; have : l=0 := by omega
      subst l; exact (sh _ j).2.2.2.2.2.2.1 (by omega) (by simpa using a)
    let I := A.image (fun i => i-1)
    have card : I.card=A.card := by
      apply card_image_iff.mpr
      intro k hk m hm eq
      have := (sh k hk).1
      have := (sh m hm).1
      change k-1=m-1 at eq; omega
    apply Nat.not_le_of_gt large
    rw [←card]
    apply g.touch st cap bad
    · intro k hk
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
      have := (sh m hm).1
      rw [show m-1+2=m+1 by omega,Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact ⟨(live m hm).1,((sh m hm).2.2.1 1 pos).trans ((sh _ j).2.2.1 1 pos).symm,
        ((sh m hm).2.2.1 0 (by omega)).trans ((sh _ j).2.2.1 0 (by omega)).symm,
        ((sh m hm).2.2.2.1 0 (by omega)).trans ((sh _ j).2.2.2.1 0 (by omega)).symm⟩
    · intro k hk m hm lt
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      have := (sh w hw).1
      have := sp w hw v hv (by omega)
      omega
  · have pos : 0 < r := by
      by_contra no; have : r = 0 := by omega
      subst r; exact (sh i a).2.2.2.2.2.2.2 j
    apply Nat.not_le_of_gt large
    apply g.touch st cap bad
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,
        ((sh k hk).2.2.1 0 (by omega)).trans ((sh i a).2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 0 (by omega)).trans ((sh i a).2.2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 1 pos).trans ((sh i a).2.2.2.1 1 pos).symm⟩
    · intro k hk m hm lt; have := sp k hk m hm lt; omega
  · have := thin i a _ j (by omega); omega

end BPE.Four
