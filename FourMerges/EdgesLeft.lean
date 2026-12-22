import FourMerges.Slots
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p : ℕ}

def Rest (t : Row) (x y z p Z o k : ℕ) :=
  t.live k ∧ ¬BothNew t z Z o k ∧ ¬Extra t x y z p Z k ∧ ¬Plain t z Z o k

theorem stripCost (h : Rewrite w t B u v o) (cap : Cap t d)
    (l r z Z : ℕ) (S : ℕ → Prop) (li : ∀ k, S k → t.live k)
    (side : ∀ k, S k → (Newer z Z o (t.L k) ∧ t.R k=r ∧ ¬Newer z Z o r) ∨
      (Newer z Z o (t.R k) ∧ t.L k=l ∧ ¬Newer z Z o l))
    (small : (∀ k, S k → (t.L k=z ∨ t.L k=Z) → t.L k=o) ∨ (∀ k, S k → (t.R k=z ∨ t.R k=Z) → t.R k=o)) :
    Size S (4*d) := by
  have a := offCost h cap
  rcases small with left|right
  · refine (((a o r).plus (a l o)).plus ((a l z).plus (a l Z))).smaller ?_ (by omega)
    intro k hk
    have e := left k hk
    have q := side k hk
    unfold Newer at q
    simp only [Unequal,Slot,li k hk,true_and]
    rcases q with m|m <;> omega
  refine (((a o r).plus (a l o)).plus ((a z r).plus (a Z r))).smaller ?_ (by omega)
  intro k hk
  have e := right k hk
  have q := side k hk
  unfold Newer at q
  simp only [Unequal,Slot,li k hk,true_and]
  rcases q with m|m <;> omega

theorem residue (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (mixed : (p=z ∧ q≠z) ∨ (q=z ∧ p≠z))
    (a : Tile n s P A) : Size (fun k => k∈A ∧ Rest t x y z p Z o k) (4*K.card) := by
  obtain ⟨l,r,co⟩ := a.round.color
  let S := fun k => k∈A ∧ Rest t x y z p Z o k
  have localNames (k) (hk : S k) :
      (t.L k=l ∨ Newer z Z o (t.L k)) ∧ (t.R k=r ∨ Newer z Z o (t.R k)) ∧
      (p=z → r≠x → (t.R k=z ∨ t.R k=Z) → t.R k=o) ∧ (q=z → l≠y → (t.L k=z ∨ t.L k=Z) → t.L k=o) := by
    obtain ⟨m,li,no,_,_⟩ := hk
    have hn : k<n := (co k m).1
    have l' : s k=l := (co k m).2.1
    have r' : s (k+1)=r := (co k m).2.2
    have lz := tr.fresh k (by omega)
    have rz := tr.fresh (k+1) (by omega)
    have lZ := tr.fresh2 k (by omega)
    have rZ := tr.fresh2 (k+1) (by omega)
    have wt := ((tr.third.live _).mp li).1
    have at' := ((tr.second.live _).mp wt).1
    have sl := (bundle tr).toRun.step.left _ at'
    have sr := (bundle tr).toRun.step.right _ at'
    have a := tr.third.step.left _ li
    have b := tr.third.step.right _ li
    have c := tr.second.step.left _ wt
    have d := tr.second.step.right _ wt
    change _ = s k ∨ s k = y ∧ _ at sl
    change _ = s (k+1) ∨ s (k+1)=x ∧ _ at sr
    unfold Newer
    exact ⟨by omega,by omega,by omega,by omega⟩

  have side (k) (hk : S k) :
      (Newer z Z o (t.L k) ∧ t.R k=r ∧ ¬Newer z Z o r) ∨
      (Newer z Z o (t.R k) ∧ t.L k=l ∧ ¬Newer z Z o l) := by
    obtain ⟨e,f,_⟩ := localNames k hk
    obtain ⟨_,li,no,_,m⟩ := hk
    by_cases h : Newer z Z o (t.L k)
    · have j := fun q => no ⟨li,h,q⟩
      have eq := f.resolve_right j
      exact .inl ⟨h,eq,eq ▸ j⟩
    have eq := e.resolve_right h
    exact .inr ⟨by by_contra b; exact m ⟨li,h,b⟩,eq,eq ▸ h⟩
  apply stripCost tr.third tr.fourth.best l r z Z S (fun k hk => hk.2.1) side
  rcases mixed with ⟨eq,_⟩|⟨eq,ne⟩
  · by_cases a : r=x
    case neg => exact .inr (fun k hk => (localNames k hk).2.2.1 eq a)
    left
    intro k hk e
    have b := side k hk
    have neg := hk.2.2.2.1
    simp only [Extra,eq,ite_true,Unequal,Slot,hk.2.1,true_and] at neg
    unfold Newer at b;omega
  by_cases a : l=y
  case neg => exact .inl (fun k hk => (localNames k hk).2.2.2 eq a)
  right
  intro k hk e
  have b := side k hk
  have neg := hk.2.2.2.1
  simp only [Extra,ne,ite_false,Unequal,Slot,hk.2.1,true_and] at neg
  unfold Newer at b;omega
end BPE.Four
