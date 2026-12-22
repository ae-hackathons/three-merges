import FourMerges.Stock
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}


theorem singleLimit {p R : ℕ} (g : FourRun n s G x y z p q Z b c d) {L : ℕ}
    (cost : ∀ {A}, Color (input n s) A u v → Spaced (input n s) A → ¬Flip x y u v → A.card ≤ L) :
    Limit n s R (Huge n s x y b 0 u v) (L - R) := by
  intro A e w
  have h : Color (input n s) A u v ∧
      (A=∅ ∨ (¬ Flip x y u v ∧ Spaced (input n s) A)) := by
    induction w with
    | nil => exact ⟨by simp [Color],.inl rfl⟩
    | @add S L P _ _ t sub tag big ih =>
      obtain ⟨la,reg,col⟩ := tag
      obtain ⟨cl,old⟩ := ih
      have full : Color (input n s) (L ∪ S) u v :=
        fun i hi => (mem_union.mp hi).elim (cl i) (col i)
      refine ⟨full,.inr ⟨reg,?_⟩⟩
      by_cases ne : u=v
      · subst v
        have thin : Sparse L := by
          rcases old with eq|⟨_,sp⟩
          · rw [eq]; simp [Sparse]
          · exact fun _ hi _ hj lt => gap sp hi hj lt
        have all := join_thin thin t.round.thin (noRepeat g reg t sub col cl (by omega)) (Subset.refl _)
        exact fun i hi j hj lt => interval (full j hj).1 (all i hi j hj lt)
      · exact sepcol full ne
  have := w.mass
  rcases h with ⟨co,eq|⟨reg,sp⟩⟩
  · have z0 : A.card = 0 := by simp [eq]
    omega
  · have := g.cap _ _ _ co sp
    have := cost co sp reg
    omega


theorem stockCost {a U L : ℕ} (bc : c≤b) (ab : 2*b≤a)
    (l : L = stock a b c d) (basic : U ≤ a+3*M b c d)
    (sum : ∀ r : ℕ, r ≤ L → (r=L ∨ r=b+2*d) →
      U ≤ 4*r+(max ((a-r)+(M b c d-r)) (2*a-3*r)+(L-r))) :
    9*U ≤ 16*(a+b+c+d) := by
  have m : M b c d ≤ 2*b := min_le_left .. 
  have ml : b+c ≤ M b c d := by unfold M D;omega
  have mt : M b c d ≤ b+c+2*d := by unfold M D;omega
  have l1 : L ≤ b+c := by rw [l];exact min_le_left ..
  have l2 : L+2*b ≤ a+c+2*d := by unfold stock D at l;omega
  have full := sum L le_rfl (.inl rfl)
  have full2 : U ≤ a+M b c d+2*L ∨ U ≤ 2*a+L := by omega
  have small : U ≤ a+M b c d+L+(b+2*d) ∨ U ≤ 2*a+L := by
    by_cases h : b+2*d ≤ L
    · have := sum _ h (.inr rfl);omega
    omega
  omega

variable (tr : Trace n s G H J K x y z z z Z u v o i j w t)
include tr

theorem stockSum (a : Color (input n s) A b c) (sp : Spaced (input n s) A) (fl : ¬Flip x y b c) :
    A.card ≤ stock G.card H.card J.card K.card ∧
    (¬ (b=v ∧ c=u) → A.card ≤ H.card+2*K.card) := by
  by_cases h : A.Nonempty
  · obtain ⟨k,hk⟩ := h
    have hn : k<n := (a k hk).1
    have e : s k=b := (a k hk).2.1
    have f : s (k+1)=c := (a k hk).2.2
    have bz : b≠z := e ▸ tr.fresh _ (by omega)
    have bf : b≠Z := e ▸ tr.fresh2 _ (by omega)
    have cz : c≠z := f ▸ tr.fresh _ (by omega)
    have cf : c≠Z := f ▸ tr.fresh2 _ (by omega)
    rcases split_pair (bundle tr).toRun.step a sp fl with ⟨_,tw⟩|⟨_,tw⟩
    · exact stockR tr bz bf cz cf tw
    · exact stockL tr cz cf bz bf tw
  rw [not_nonempty_iff_eq_empty.mp h];simp

theorem doubled_four
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g := bundle tr
  have two := inventory g.toRun tr.second tr.diff (A:=∅) (.inl (by simp))
  rw [card_empty,zero_add] at two
  let L := stock G.card H.card J.card K.card
  have ml : H.card+J.card ≤ M H.card J.card K.card := by have := bc tr; unfold M D;omega
  have lm : L ≤ M H.card J.card K.card := (min_le_left ..).trans ml
  apply stockCost (bc tr) two (L:=L) rfl
  · have first : Limit n s (M H.card J.card K.card) (Special s n x y)
        (G.card-M H.card J.card K.card) := fun w => Stack.first (basicPay g) le_rfl w
    have := total first (basicSort g) t1 t2 t3 t4
    have e : M H.card J.card K.card ≤ 2*H.card := min_le_left ..
    omega
  intro r lr alt
  have first : Limit n s r (Special s n x y)
      (max ((G.card-r)+(M H.card J.card K.card-r)) (2*G.card-3*r)) := by
    unfold Limit
    by_cases m : r < M H.card J.card K.card
    · exact specialBudget g (basicPay g) m
    intro w
    have := Stack.first (basicPay g) (Nat.le_of_not_lt m) w
    omega
  have one : Limit n s r (Huge n s x y H.card 0 v u) (L-r) :=
    singleLimit g (fun a sp fl => (stockSum tr a sp fl).1)
  refine total (splitLimit first one) ?_ t1 t2 t3 t4
  intro P S tile big
  obtain ⟨k,l,co⟩ := tile.round.color
  by_cases f : Flip x y k l
  · exact .inl (specialOf co f)
  have ss := stockSum tr co tile.round.space f
  have m : k=v ∧ l=u := by by_contra h;have := ss.2 h;unfold L at *;omega
  obtain ⟨rfl,rfl⟩ := m
  exact .inr ⟨by unfold L at *;omega,f,co⟩
omit tr in
theorem one_new_required {p : ℕ} (path : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card) < 9*(A.card+B.card+C.card+F.card)) :
    (p=z ∧ q≠z) ∨ (q=z ∧ p≠z) := by
  by_cases hp : p=z
  · subst p
    by_cases hq : q=z
    · subst q; exact (Nat.not_le_of_gt fail (doubled_four path t1 t2 t3 t4)).elim
    exact .inl ⟨rfl,hq⟩
  by_cases hq : q=z
  · exact .inr ⟨hq,hp⟩
  exact (Nat.not_le_of_gt fail (original_four path hp hq t1 t2 t3 t4)).elim

end BPE.Four
