import FourMerges.Half

namespace BPE.Four
open Finset
variable {n x y z p q Z u v W' i j : ℕ} {s : ℕ → ℕ} {A B C F G H J K : Cuts}
  {w t : Row}

/-- Pull a disjoint pack back one round. A new token has fixed endpoints. -/
theorem monotone (st : Step w t G x y z) (cap : Cap w G.card)
    (fr : ∀ i, w.live i → w.L i ≠ z ∧ w.R i ≠ z)
    (next : Choice t H p q) : H.card ≤ G.card := by
  apply cap H (if p=z then y else p) (if q=z then x else q)
  · intro i hi
    obtain ⟨li,l,r⟩ := next.pair i hi
    have e := ((st.keep i).mp li).1
    obtain ⟨m,k⟩ := fr _ e
    have := st.left i li
    have := st.right i li
    exact ⟨e,by split <;> omega,by split <;> omega⟩
  · intro i hi j hj lt
    obtain ⟨k,a,b,c⟩ := next.space i hi j hj lt
    exact ⟨k,a,b,((st.keep _).mp c).1⟩

structure Trace (n : ℕ) (s : ℕ → ℕ) (G H J K : Cuts) (x y z p q Z u v W' i j : ℕ)
    (w t : Row) : Prop where
  first : Choice (input n s) G x y
  scan : ∀ k, k < n → s k = x → s (k+1) = y → k ∈ G ∨ (0 < k ∧ k-1 ∈ G)
  fresh : ∀ k, k ≤ n → s k ≠ z
  fx : x ≠ z
  fy : y ≠ z
  fresh2 : ∀ k, k ≤ n → s k ≠ Z
  diff : z ≠ Z
  second : Rewrite (after n s G z) w H p q Z
  third : Rewrite w t J u v W'
  fourth : Choice t K i j

variable (r : Trace n s G H J K x y z p q Z u v W' i j w t)
include r

theorem ab : H.card ≤ G.card := by
  have g : Run n s G x y z H.card J.card :=
    ⟨r.first.best,r.first.pair,r.first.space,r.scan,r.fresh,r.fx,r.fy,
      r.second.choice.best,w,H,p,q,Z,r.second.step,r.third.choice.best⟩
  apply monotone g.step r.first.best _ r.second.choice
  intro k hk
  change k < n at hk
  exact ⟨r.fresh k (by omega),r.fresh (k+1) (by omega)⟩

theorem bc : J.card ≤ H.card := by
  apply monotone r.second.step r.second.choice.best _ r.third.choice
  intro k hk
  have hn : k < n := hk.1
  have := r.diff
  have := r.fresh2 k (by omega)
  have := r.fresh2 (k+1) (by omega)
  simp only [after]
  split <;> split <;> omega

def bundle (r : Trace n s G H J K x y z p q Z u v W' i j w t) :
    FourRun n s G x y z p q Z H.card J.card K.card where
  cap := r.first.best
  chosen := r.first.pair
  sep := r.first.space
  scan := r.scan
  fresh := r.fresh
  fx := r.fx
  fy := r.fy
  tail := ⟨r.second.choice.best,w,H,p,q,Z,r.second.step,r.third.choice.best⟩
  w := w
  h := H
  step2 := r.second.step
  new2 := r.fresh2
  diff := r.diff
  last := ⟨r.third.choice.best,t,J,u,v,W',r.third.step,r.fourth.best⟩
  mono := bc r

/-- All input lengths, unrestricted choice of pairs, partial comparator. -/
theorem greedy_four (t1 : Tile n s ∅ A) (t2 : Tile n s A B)
    (t3 : Tile n s (A ∪ B) C) (t4 : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 2*(G.card+H.card+J.card+K.card) :=
  half (bundle r) t1 t2 t3 t4

end BPE.Four
