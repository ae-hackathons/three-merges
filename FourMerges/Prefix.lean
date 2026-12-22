import FourMerges.Joint
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p : ℕ}
theorem largeLimit (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (mixed : (p=z ∧ q≠z) ∨ (q=z ∧ p≠z)) :
    Limit n s (H.card+J.card) (LargeGroup n s x y z p q) (2*(G.card-(H.card+J.card))) := by
  intro S e st
  have bound : S.card ≤ 2*G.card+H.card := by
    have clean (ne : x≠y) : Shield s x y S := by
      induction st with
      | nil => simp [Shield]
      | add w a sub _ big ih => exact shield_add (bundle tr).toRun ne a ih sub (by omega)
    obtain ⟨U,V,rfl,ds,ha,hv⟩ := grouped tr mixed st
    rcases hv with rfl|⟨l,m,co,sp,br⟩
    · rw [union_empty];have := twice (bundle tr) ha;omega
    rw [card_union_of_disjoint ds]
    exact jointRoom tr mixed ha co sp br clean
  rcases st.count with ⟨_,z⟩|⟨⟨P,a⟩,m⟩|⟨_,m⟩|m
  · omega
  · have := a.round.third (bundle tr).toRun;omega
  · cases st with
    | nil => omega
    | @add E W Q j old tile inc tag big =>
      rw [sumcard tile inc] at m
      have := tile.round.third (bundle tr).toRun
      rcases old.count with ⟨zero,_⟩|⟨⟨P,a⟩,_⟩|⟨_,z⟩|z
      · rw [zero,card_empty] at m;omega
      · have := a.round.third (bundle tr).toRun;omega
      · rw [sumcard tile inc] at bound;omega
      · rw [sumcard tile inc] at bound;omega
  · omega

theorem mixed_prefix (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (mixed : (p=z ∧ q≠z) ∨ (q=z ∧ p≠z))
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 2*(G.card+H.card+J.card) := by
  let g := bundle tr
  have := total (largeLimit tr mixed) (fun a h => classifyBig g a h) t1 t2 t3 t4
  have := t1.round.third g.toRun
  have := t2.round.third g.toRun
  have := t3.round.third g.toRun
  have := t4.round.third g.toRun
  omega

/-- No restriction on the names in any round. -/
theorem fourth_share (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (share : G.card+H.card+J.card ≤ 8*K.card)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have side := one_new_required tr t1 t2 t3 t4 fail
  have := mixed_prefix tr side t1 t2 t3 t4
  omega
end BPE.Four
