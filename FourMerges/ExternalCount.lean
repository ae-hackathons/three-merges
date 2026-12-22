import FourMerges.ExternalSide
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable {a : ℕ}
theorem sideArithmetic (bad : Loss a b c d A B C F)
    (h : A.card+B.card≤a+(c+3*min c (2*d)))
    (k : u≠x → A.card+B.card≤a+(2*c+2*min c d))
    (m : A.card+B.card≤a+2*b)
    (cc : LinkCost n s x y q u v b c d C) (ff : Light n s x y q u v b c d F) : False := by
  obtain ⟨_,_,cap,ux,uq⟩ := cc
  have four : A.card+B.card+C.card+F.card≤4*a := by
    have := bad.one; have := bad.two; have := bad.three; have := bad.four; omega
  have ab' : A.card+B.card≤2*a := by have := bad.one;have := bad.two;omega
  have fail := bad.bad
  have sm := bad.small
  have p : A.card+B.card≤a+c+6*d := by omega
  have r : A.card+B.card≤a+2*c+4*d := by
    have : A.card+B.card≤a+4*c := by omega
    omega
  clear h
  rcases ff with h'|⟨f,s',t'⟩
  · have := h'.1; omega
  have l : F.card≤2*c := f.trans (min_le_left ..)
  have j : F.card≤c+2*d := f.trans (min_le_right ..)
  by_cases ex : u=x
  · have := ux ex; have := s' (.inl ex); omega
  have tail : A.card+B.card≤a+2*c+2*d := by have := k ex;omega
  by_cases g : u=q
  · have := s' (.inr g);omega
  by_cases eq : u=y ∧ v=q
  · have := t' eq.1 eq.2;omega
  have := uq g eq
  omega

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr
theorem colDifferent (ne : x≠y) (ext : Away x y z q) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A l x) (cb : Color (input n s) B r x)
    (ha : min H.card (D J.card K.card)<A.card) (hb : min H.card (D J.card K.card)<B.card) :
    r≠l := by
  rintro rfl
  exact Loss.distinct (bundle tr) ext.2.2.symm a bad ca cb ha hb (.inl ne)

theorem twoColumns (ne : x≠y) (ext : Away x y z q) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ta : GoodEnd n s x H.card J.card K.card A) (tb : GoodEnd n s x H.card J.card K.card B)
    (cc : LinkCost n s x y q u v H.card J.card K.card C)
    (ff : Light n s x y q u v H.card J.card K.card F) : False := by
  obtain ⟨ha,l,ca⟩ := ta
  obtain ⟨hb,r,cb⟩ := tb
  have rl := colDifferent tr ne ext a bad ca cb ha hb
  have both := (TailSet.single a.a ca).extend a.b cb (by simp [rl])
  have e := extension_column tr ne ext.1 ext.2.2 both (k:=4) (by
    rw [card_insert_of_notMem (by simp [rl]),card_singleton]) (by decide)
  rw [card_union_of_disjoint a.ab.sep] at e
  apply sideArithmetic bad e.1 e.2 _ cc ff
  have := bad.one
  have := bad.two
  by_cases h : l=y
  · obtain ⟨_,t⟩ := a.b
    have := (regularM (bundle tr) cb t.round.space (by unfold Flip; omega)).trans (min_le_left ..)
    omega
  obtain ⟨_,t⟩ := a.a
  have := (regularM (bundle tr) ca t.round.space (by unfold Flip; omega)).trans (min_le_left ..)
  omega

theorem colNormal (_ne : x≠y) (ext : Away x y z q) (a : Rule n s A)
    (co : Color (input n s) A l x) (ly : l≠y) (lq : l≠q) : A.card≤H.card+J.card := by
  obtain ⟨_,t'⟩ := a
  by_contra! hi
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<A.card by omega)
  have e : s k=l := (co k hk).2.1
  have h : s (k+1)=x := (co k hk).2.2
  have fx := tr.fx
  obtain ⟨a,b,c⟩ := ext
  rcases classifyBig (bundle tr) t' hi with p|⟨m,r,col,br⟩
  · have := (p k hk).2
    unfold Flip at this;omega
  have : s k=m := (col k hk).2.1
  have : s (k+1)=r := (col k hk).2.2
  unfold Branch Hit at br
  omega

theorem threeColumns (ne : x≠y) (ext : Away x y z q) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ta : GoodEnd n s x H.card J.card K.card A) (tb : GoodEnd n s x H.card J.card K.card B)
    (tc : GoodEnd n s x H.card J.card K.card C)
    (tf : GoodEnd n s x H.card J.card K.card F ∨ Light n s x y q u v H.card J.card K.card F ∨
      LinkCost n s x y q u v H.card J.card K.card F) : False := by
  obtain ⟨ha,l,ca⟩ := ta
  obtain ⟨hb,r,cb⟩ := tb
  obtain ⟨hc,m,cc⟩ := tc
  have rl := colDifferent tr ne ext a bad ca cb ha hb
  have ml := colDifferent tr ne ext a.mid bad.mid ca cc ha hc
  have mr := colDifferent tr ne ext a.swap.mid bad.swap.mid cb cc hb hc
  have p := (TailSet.single a.a ca).extend a.b cb (by simp [rl])
  have three := p.extend a.c cc (by simp [ml,mr])
  rcases tf with ⟨hf,k,cf⟩|side
  · have kl := colDifferent tr ne ext a.last.mid bad.last.mid ca cf ha hf
    have kr := colDifferent tr ne ext a.swap.last.mid bad.swap.last.mid cb cf hb hf
    have km := colDifferent tr ne ext a.mid.swap.last.mid bad.mid.swap.last.mid cc cf hc hf
    have four := three.extend a.f cf (by simp [kl,kr,km])
    have e := (extension_column tr ne ext.1 ext.2.2 four (k:=6) (by
      rw [card_insert_of_notMem (by simp [kl,kr,km]),card_insert_of_notMem (by simp [ml,mr]),
        card_insert_of_notMem (by simp [rl]),card_singleton]) (by decide)).1
    rw [a.count] at e
    obtain ⟨l,k,p,i,j,m,n⟩ := bad
    omega
  have e := extension_column tr ne ext.1 ext.2.2 three (k:=5) (by
    rw [card_insert_of_notMem (by simp [ml,mr]),card_insert_of_notMem (by simp [rl]),
      card_singleton]) (by decide)
  rw [a.firstThree] at e
  have cap : A.card+B.card+C.card≤2*G.card+H.card+J.card := by
    have := bad.one;have := bad.two;have := bad.three
    have := colNormal tr ne ext a.a ca
    have := colNormal tr ne ext a.b cb
    have := colNormal tr ne ext a.c cc
    by_cases p : l≠y ∧ l≠q
    · have := colNormal tr ne ext a.a ca p.1 p.2;omega
    by_cases t : r≠y ∧ r≠q
    · have := colNormal tr ne ext a.b cb t.1 t.2;omega
    have := colNormal tr ne ext a.c cc (by omega) (by omega);omega
  have := bc tr
  have f : F.card≤H.card+J.card ∧ (u=x → F.card≤H.card+K.card) := by
    rcases side with (h|⟨k,t,_⟩)|⟨_,_,b,c,_⟩
    · have := h.1;omega
    · unfold D at k
      exact ⟨by omega,fun g => by have := t (.inl g);omega⟩
    exact ⟨b,c⟩
  obtain ⟨l,k,p,i,j,m,n⟩ := bad
  by_cases ux : u=x
  · have := f.2 ux;omega
  have := e.2 ux;omega
end BPE.Four

