import FourMerges.SelfTall
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x x z z q Z u v o i j w t)
include tr

theorem threeEnds (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ea : Ends n s x A) (eb : Ends n s x B) (ec : Ends n s x C)
    (low : F.card≤H.card+J.card) : False := by
  obtain ⟨l,ca⟩ := ea
  obtain ⟨r,cb⟩ := eb
  obtain ⟨m,cc⟩ := ec
  have rl : r≠l := by rintro rfl;exact selfDifferent tr qx qz a bad ca cb
  have ml : m≠l := by rintro rfl;exact selfDifferent tr qx qz a.mid bad.mid ca cc
  have mr : m≠r := by rintro rfl;exact selfDifferent tr qx qz a.swap.mid bad.swap.mid cb cc
  have p := (TailSet.single a.a ca).extend a.b cb (by simp [rl])
  have three := p.extend a.c cc (by simp [ml,mr])
  have e := selfColumn tr qx qz three (by
    rw [card_insert_of_notMem (by simp [ml,mr]),card_insert_of_notMem (by simp [rl]),card_singleton])
  have safe : ∀ i∈A ∪ B ∪ C, i+1∈A ∪ B ∪ C → i+1∉G := by
    have same {S} (g : Rule n s S) {k} (h : k∈S) (j : k+1∈S) : k+1∉G := by
      obtain ⟨_,t⟩ := g
      have := t.round.thin _ h _ j (by omega);omega
    intro k hk j
    simp only [mem_union] at hk j
    rcases hk with (h|h)|h <;> rcases j with (j|j)|j
    · exact same a.a h j
    · exact spendSafe tr qx qz a bad ca cb h j
    · exact spendSafe tr qx qz a.mid bad.mid ca cc h j
    · exact spendSafe tr qx qz a.swap bad.swap cb ca h j
    · exact same a.b h j
    · exact spendSafe tr qx qz a.swap.mid bad.swap.mid cb cc h j
    · exact spendSafe tr qx qz a.mid.swap bad.mid.swap cc ca h j
    · exact spendSafe tr qx qz a.swap.mid.swap bad.swap.mid.swap cc cb h j
    exact same a.c h j
  have h := e safe
  rw [a.firstThree] at h
  obtain ⟨l,k,p,i,j,m,n⟩ := bad
  omega

theorem selfExtension (qx : q≠x) (qz : q≠z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have a := contest t1 t2 t3 t4
  have b := loss (bundle tr) t1 t2 t3 t4 fail
  have all {A B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F) :
      Ends n s x A := by
    by_contra no
    have v := selfOther tr qx qz g.a (selfTall tr qx qz g l) no
    have other {U V W} (j : Contest n s A U V W) (m : Loss G.card H.card J.card K.card A U V W) :
        Ends n s x U := by
      by_contra h
      exact selfDifferent tr qx qz j m v (selfOther tr qx qz j.b (selfTall tr qx qz j.swap m.swap) h)
    have low := (selfNonX tr g.a (fun h => no ⟨_,h⟩)).2 (fun h => no ⟨_,h⟩)
    exact threeEnds tr qx qz g.swap.mid.last l.swap.mid.last
      (other g l) (other g.mid l.mid) (other g.last.mid l.last.mid) low
  have kind {A B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F) :
      Color (input n s) A x x ∨ Color (input n s) A q x := by
    by_contra! h
    exact threeEnds tr qx qz g.swap.mid.last l.swap.mid.last
      (all g.swap l.swap) (all g.mid.swap l.mid.swap) (all g.last.mid.swap l.last.mid.swap)
      ((selfNonX tr g.a h.1).2 h.2)
  rcases kind a b with p|p <;> rcases kind a.swap b.swap with r|r <;>
    rcases kind a.mid.swap b.mid.swap with m|m
  all_goals first | exact selfDifferent tr qx qz a b p r |
    exact selfDifferent tr qx qz a.mid b.mid p m | exact selfDifferent tr qx qz a.swap.mid b.swap.mid r m
end BPE.Four

