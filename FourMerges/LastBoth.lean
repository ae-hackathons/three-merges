import FourMerges.LastBack
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z y Z u v o i j w t)
include tr

theorem oneCheap (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (nc : Normal n s x y C) (nf : Normal n s x y F)
    (ch : D J.card K.card<C.card) (fh : D J.card K.card<F.card) :
    (C.card≤H.card+J.card ∧ C.card≤J.card+D J.card K.card) ∨
    (F.card≤H.card+J.card ∧ F.card≤J.card+D J.card K.card) := by
  by_cases e : Color (input n s) C y y
  case neg => exact .inl (lowNormal tr ne a.c nc e)
  exact .inr (lowNormal tr ne a.f nf (fun f =>
    Loss.distinct (bundle tr) tr.fy.symm a.mid.swap.last.mid bad.mid.swap.last.mid e f
      ((min_le_right ..).trans_lt ch) ((min_le_right ..).trans_lt fh) (.inl ne)))

theorem payLarge (ne : x≠y) (a : Contest n s A B C F)
    (lead : Lead n s x y H.card A) (nr : Normal n s x y C)
    (hi : max H.card (D J.card K.card)<C.card) :
    A.card+C.card≤G.card+D J.card K.card := by
  have sub := leadSub tr ne lead
  rcases (finalSplit tr a.c nr).2 (by unfold D at hi;omega) with ⟨r,ry,co⟩|⟨r,rx,co⟩
  · have ds := lastTx tr ne a.ac lead (by omega) co ry
    have k := card_le_card (union_subset sub (spendSub (A:=C) (G:=G)))
    rw [card_union_of_disjoint ds] at k
    have := (spendLast tr ne a.c co ry).1
    unfold D;omega
  have ds := lastY tr ne rx a.ac lead (by omega) co
  have k := card_le_card (union_subset (show AfterSet A ⊆ AfterSet G from image_mono _ sub)
    (show Fee G C ⊆ AfterSet G from inter_subset_right))
  rw [card_union_of_disjoint (feeSep ds),afterSize,afterSize] at k
  have := freeAdd (A:=C) (G:=G)
  have := afterYBound tr ne rx a.c co
  omega

theorem bothLarge (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) (rev : Color (input n s) B y x)
    (nc : Normal n s x y C) (nf : Normal n s x y F)
    (hi : max H.card (D J.card K.card)<C.card)
    (hj : max H.card (D J.card K.card)<F.card) : False := by
  have sub := leadSub tr ne lead
  have two := bad.two
  have strong := bad.strong
  obtain ⟨cm,c⟩ := finalSplit tr a.c nc
  obtain ⟨fm,f⟩ := finalSplit tr a.f nf
  rcases c (by unfold D at hi;omega) with tc|tc <;> rcases f (by unfold D at hj;omega) with tf|tf
  · obtain ⟨r,ry,co⟩ := tc
    obtain ⟨p,py,cf⟩ := tf
    have ds := lastTx tr ne a.ac lead (by omega) co ry
    have dt := lastTx tr ne a.af lead (by omega) cf py
    have k := card_le_card (union_subset (union_subset sub (spendSub (A:=C) (G:=G))) (spendSub (A:=F)))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dt,spendApart a.cf.sep⟩),
      card_union_of_disjoint ds] at k
    have := (spendLast tr ne a.c co ry).1
    have := (spendLast tr ne a.f cf py).1
    unfold D at strong;omega
  · exact leftRight tr ne a bad lead rev tc tf hi hj fm
  · exact leftRight tr ne a.last bad.last lead rev tf tc hj hi cm
  obtain ⟨r,rx,co⟩ := tc
  obtain ⟨p,px,cf⟩ := tf
  have ds := lastY tr ne rx a.ac lead (by omega) co
  have dt := lastY tr ne px a.af lead (by omega) cf
  have k := card_le_card (union_subset (union_subset (show AfterSet A ⊆ AfterSet G from image_mono _ sub)
    (show Fee G C ⊆ AfterSet G from inter_subset_right))
    (show Fee G F ⊆ AfterSet G from inter_subset_right))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨feeSep dt,feesSep a.cf.sep⟩),
    card_union_of_disjoint (feeSep ds),afterSize,afterSize] at k
  have := freeAdd (A:=C) (G:=G)
  have := freeAdd (A:=F) (G:=G)
  have := afterYBound tr ne rx a.c co
  have := afterYBound tr ne px a.f cf
  omega

theorem hasBoth (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A x y) (rev : Color (input n s) B y x)
    (nc : Normal n s x y C) (nf : Normal n s x y F) : False := by
  have h := bad.one; have k := bad.two; have j := bad.three; have m := bad.four
  have fail := bad.bad
  have lead : Lead n s x y H.card A := by
    refine ⟨ca,?_⟩
    by_contra! low
    have := bad.mid.pair;have := bad.last.mid.pair
    have cheap := oneCheap tr ne a bad nc nf (by omega) (by omega)
    have := (finalSplit tr a.c nc).1.trans (min_le_left ..)
    have := (finalSplit tr a.f nf).1.trans (min_le_left ..)
    unfold D at cheap
    rcases cheap with h|h <;> omega
  have e := bad.strong
  by_cases hi : max H.card (D J.card K.card)<C.card
  · have := payLarge tr ne a lead nc hi
    exact bothLarge tr ne a bad lead rev nc nf hi (by omega)
  have hj : F.card≤max H.card (D J.card K.card) := by
    by_contra! h'
    have := payLarge tr ne a.last lead nf h';omega
  have := bad.mid.swap.last.mid.pair
  have cheap := oneCheap tr ne a bad nc nf (by omega) (by omega)
  have cc : C.card≤H.card := by omega
  have fc : F.card≤H.card := by omega
  have bound : C.card+F.card ≤ H.card+2*J.card+2*K.card := by
    unfold D at cheap;rcases cheap with h|h <;> omega
  have := bad.basic;unfold M D at this;omega
end BPE.Four

