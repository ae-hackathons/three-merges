import FourMerges.LoopCost
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr

theorem threeLow (ne : x≠y) (ext : Away x y z q)
    (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A)
    (cl : C.card≤max H.card (D J.card K.card)) (fl : F.card≤max H.card (D J.card K.card)) :
    3*J.card<B.card ∧ ¬Color (input n s) B y x := by
  have e := bad.mid.swap.last.mid.pair
  have hi := bad.strong
  have aa := bad.one; have bb := bad.two
  have := bad.three;have := bad.four
  have fail := bad.bad
  have bc : C.card≤H.card := by omega
  have bf : F.card≤H.card := by omega
  have large : G.card+3*J.card<A.card+B.card := by omega
  refine ⟨by omega,fun rev => ?_⟩
  by_cases ds : Disjoint (AfterSet A) B
  · have := backSolo tr ne ext lead a.b rev ds;omega
  have := touchGuard tr ne ext a.ab lead rev ds (k:=J.card) (.inl le_rfl)
  have := ab tr;omega

theorem fewKinds (ne : x≠y) (ext : Away x y z q)
    (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A)
    (cl : C.card≤max H.card (D J.card K.card)) (fl : F.card≤max H.card (D J.card K.card)) :
    Color (input n s) B q x ∨ Color (input n s) B y q := by
  obtain ⟨big,rev⟩ := threeLow tr ne ext a bad lead cl fl
  have high : D J.card K.card<B.card := by unfold D;omega
  have no : ¬Lead n s x y H.card B := fun h =>
    Loss.distinct (bundle tr) ext.2.2.symm a bad lead.1 h.1 (by have := lead.2;omega)
      (by omega) (.inl ne)
  by_cases col : GoodEnd n s x H.card J.card K.card B
  case neg =>
    rcases outsideColumn tr ne ext a.b no col with (⟨_,h⟩|h)|v
    · exact (Loss.distinct (bundle tr) ext.2.2.symm a bad lead.1 (h high)
        (by have := lead.2;omega) (by omega) (.inl ne)).elim
    · have := h.1;omega
    exact .inr v.2.1
  obtain ⟨_,r,co⟩ := col
  by_cases rq : r=q
  · subst r; exact .inl co
  have ry : r≠y := by rintro rfl;exact rev co
  let g := bundle tr
  obtain ⟨_,tile⟩ := a.b
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<B.card by omega)
  have hn : m<n := (co m hm).1
  have eq : s m=r := (co m hm).2.1
  have rz : r≠z := eq ▸ tr.fresh m (by omega)
  have rf : r≠Z := eq ▸ tr.fresh2 m (by omega)
  rcases split_pair g.toRun.step co tile.round.space (by unfold Flip;omega) with ⟨_,tw⟩|⟨k,_⟩
  case inr => exact (k rfl).elim
  exfalso;apply Nat.not_le_of_gt big
  apply divide tw
  intro L R p sl h sr
  have := stillBound tr.second.step tr.third.choice.best p sl rq tr.fx (.inl rz)
  have := good g.step2 g.last h sr (by unfold Flip;omega) ⟨rf,tr.diff⟩
  unfold D at *;omega

theorem someHigh (ne : x≠y) (ext : Away x y z q)
    (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) :
    BranchHigh n s x y q H.card J.card K.card B ∨ BranchHigh n s x y q H.card J.card K.card C ∨
    BranchHigh n s x y q H.card J.card K.card F := by
  by_contra! no
  let low := fun S : Cuts => S.card≤max H.card (D J.card K.card)
  have aux {U V W} (g : Contest n s A U V W) (l : Loss G.card H.card J.card K.card A U V W)
      (m : ¬BranchHigh n s x y q H.card J.card K.card U) :
      low U ∨ (D J.card K.card<U.card ∧ Color (input n s) U y x) := by
    by_cases p : low U
    · exact .inl p
    unfold low at p
    exact .inr ⟨by omega,(rowList tr ne ext g l lead (by omega)).resolve_left (fun h => m ⟨by omega,h⟩)⟩
  have notRev {U V W} (g : Contest n s A U V W) (l : Loss G.card H.card J.card K.card A U V W)
      (p : D J.card K.card<U.card ∧ Color (input n s) U y x)
      (m : ¬BranchHigh n s x y q H.card J.card K.card V)
      (h : ¬BranchHigh n s x y q H.card J.card K.card W) : False := by
    have v := (aux g.mid l.mid m).resolve_right (fun q =>
      Loss.distinct (bundle tr) ext.2.2.symm g.swap.mid l.swap.mid p.2 q.2
        (by have := p.1;omega) (by have := q.1;omega) (.inl ne))
    have w := (aux g.last.mid l.last.mid h).resolve_right (fun q =>
      Loss.distinct (bundle tr) ext.2.2.symm g.swap.last.mid l.swap.last.mid p.2 q.2
        (by have := p.1;omega) (by have := q.1;omega) (.inl ne))
    exact (threeLow tr ne ext g l lead v w).2 p.2
  have b := (aux a bad no.1).resolve_right (fun p => notRev a bad p no.2.1 no.2.2)
  have c := (aux a.mid bad.mid no.2.1).resolve_right (fun p => notRev a.mid bad.mid p no.1 no.2.2)
  have f := (aux a.last.mid bad.last.mid no.2.2).resolve_right (fun p => notRev a.last.mid bad.last.mid p no.1 no.2.1)
  have dup {U V W} (g : Contest n s A U V W) (l : Loss G.card H.card J.card K.card A U V W)
      (m : low U) (h : low V) {j k}
      (p : Color (input n s) U j k) (r : Color (input n s) V j k) : False := by
    have := l.swap.mid.pair; unfold low at *
    exact Loss.distinct (bundle tr) ext.2.2.symm g.swap.mid l.swap.mid p r (by omega) (by omega) (.inl ne)
  rcases fewKinds tr ne ext a bad lead c f with x1|x1 <;>
    rcases fewKinds tr ne ext a.mid bad.mid lead b f with x2|x2 <;>
    rcases fewKinds tr ne ext a.last.mid bad.last.mid lead b c with x3|x3
  all_goals first | exact dup a bad b c x1 x2 | exact dup a.last bad.last b f x1 x3 |
    exact dup a.mid.last bad.mid.last c f x2 x3
end BPE.Four

