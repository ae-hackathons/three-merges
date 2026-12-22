import FourMerges.LastShared
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z y Z u v o i j w t)
include tr

theorem lowNormal (ne : x≠y) (a : Rule n s A) (nr : Normal n s x y A)
    (no : ¬Color (input n s) A y y) :
    A.card≤H.card+J.card ∧ A.card≤J.card+D J.card K.card := by
  by_cases hi : J.card<A.card
  · rcases (finalSplit tr a nr).2 hi with ⟨r,ry,co⟩|⟨r,rx,co⟩
    · have k := lastRight tr ne a ry co hi
      exact ⟨k.1,k.2.1⟩
    have ry : r≠y := by rintro rfl;exact no co
    have k := lastLeft tr ne a rx ry co hi
    exact ⟨k.1,k.2.1⟩
  omega

theorem normalHeight (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (_b : Normal n s x y B) (c : Normal n s x y C) (f : Normal n s x y F) :
    J.card+2*K.card<B.card := by
  have cm := ((finalSplit tr a.c c).1).trans (min_le_left ..)
  have fm := ((finalSplit tr a.f f).1).trans (min_le_left ..)
  have hi := bad.mid.swap.last.mid.pair
  have cap : C.card≤H.card+J.card ∨ F.card≤H.card+J.card := by
    by_contra! no
    have p : Color (input n s) C y y := by by_contra k;have := (lowNormal tr ne a.c c k).1;omega
    have q : Color (input n s) F y y := by by_contra k;have := (lowNormal tr ne a.f f k).1;omega
    exact Loss.distinct (bundle tr) tr.fy.symm a.mid.swap.last.mid bad.mid.swap.last.mid
      p q (by omega) (by omega) (.inl ne)
  have := bad.bad;have := bad.one;have := bad.three;have := bad.four;have := bad.small
  omega

theorem threeNormals (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (b : Normal n s x y B) (c : Normal n s x y C) (f : Normal n s x y F) : False := by
  let ok := fun S : Cuts => D J.card K.card<S.card
  let L := fun S => ok S ∧ Color (input n s) S y y ∧ S.card≤M H.card J.card K.card
  let V := fun S => ok S ∧ Color (input n s) S y u ∧ u≠x ∧ u≠y
  let R := fun S => ok S ∧ FirstHigh n s x y z Z u v S ∧ S.card≤H.card+J.card
  have ty {B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F)
      (p : Normal n s x y B) (h : Normal n s x y C) (k : Normal n s x y F) :
      L B ∨ V B ∨ R B := by
    have big := normalHeight tr ne g l p h k
    have e : ok B := (min_le_right ..).trans_lt big
    by_cases y' : Color (input n s) B y y
    · exact .inl ⟨e,y',(finalSplit tr g.b p).1⟩
    rcases (finalSplit tr g.b p).2 (by omega) with ⟨r,ry,co⟩|⟨r,rx,co⟩
    · have s := lastRight tr ne g.b ry co (by omega)
      exact .inr (.inr ⟨e,s.2.2.2 big,s.1⟩)
    have ry : r≠y := by rintro rfl;exact y' co
    have eq := (lastLeft tr ne g.b rx ry co (by omega)).2.2.2 big
    subst r;exact .inr (.inl ⟨e,co,rx,ry⟩)
  have diff {B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F)
      {p q} (hb : ok B) (hc : ok C) (cb : Color (input n s) B p q)
      (cc : Color (input n s) C p q) : False :=
    Loss.distinct (bundle tr) tr.fy.symm g.swap.mid l.swap.mid cb cc
      ((min_le_right ..).trans_lt hb) ((min_le_right ..).trans_lt hc) (.inl ne)
  refine threeTypes (L:=L) (M:=V) (R:=R) (fun g l p q => diff g l p.1 q.1 p.2.1 q.2.1)
    (fun g l p q => diff g l p.1 q.1 p.2.1 q.2.1) ?_ ?_
    a bad (ty a bad b c f) (ty a.mid bad.mid c b f) (ty a.last.mid bad.last.mid f b c)
  · rintro B C F g l ⟨p,⟨r,_,rz,rf,cb,e⟩,_⟩ ⟨q,⟨m,_,mz,mf,cc,h⟩,_⟩
    have eq : m=r := by omega
    rw [eq] at cc;exact diff g l p q cb cc
  rintro B C F g l ⟨p,cb,bm⟩ ⟨q,cc,ux,uy⟩ ⟨_,⟨r,ry,_,_,_,e⟩,cap⟩
  exact shareImpossible tr ne ux uy (by omega) g.swap.mid.last l.swap.mid.last
    cb cc p q bm cap
end BPE.Four

