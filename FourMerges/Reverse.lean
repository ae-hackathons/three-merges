import FourMerges.Reflect
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

namespace Reflect
theorem Mirror.near (g : Mirror n w t) : Neighbors t i j ↔ Neighbors w (f n j) (f n i) := by
  constructor
  · rintro ⟨a,b,c,h⟩
    have := g.lim' j b
    refine ⟨(g.live j).mp b,(g.live i).mp a,by unfold f; (repeat' split) <;> omega,fun e => h ?_⟩
    have := g.symm.between e (low (g.lim' i a))
    rwa [inv,inv] at this
  · rintro ⟨a,b,c,h⟩
    have k := (g.live i).mpr b
    have l := (g.live j).mpr a
    have := g.lim' i k
    have hj := g.lim' j l
    exact ⟨k,l,by unfold f at c; (repeat' split at c) <;> omega,fun e => h (g.between e hj)⟩

theorem Mirror.rewrite {w' t' : Row} (g : Mirror n w w') (m : Mirror n t t')
    (h : Rewrite w t A x y z) : Rewrite w' t' (back n A) y x z := by
  refine ⟨g.choice h.choice,?_,?_,?_,?_⟩
  · intro i j a
    rw [g.right i a.1,g.left j a.2.1]
    exact (h.coherent _ _ (g.near.mp a)).symm
  · intro i
    rw [m.live,g.live,mem,h.live]
  · intro i hi
    have l := (m.live i).mp hi
    have li := (g.live i).mpr ((h.live _).mp l).1
    rw [m.left i hi,g.left i li]
    rcases h.after_ _ l with ⟨⟨j,hj,e⟩,a⟩|⟨k,a⟩
    · exact .inl ⟨⟨_,enter.mpr hj,g.near.mpr (by rw [inv]; exact e)⟩,a⟩
    · exact .inr ⟨fun ⟨j,hj,e⟩ => k ⟨_,mem.mp hj,g.near.mp e⟩,a⟩
  · intro i hi
    have l := (m.live i).mp hi
    have li := (g.live i).mpr ((h.live _).mp l).1
    rw [m.right i hi,g.right i li]
    rcases h.before _ l with ⟨⟨j,hj,e⟩,a⟩|⟨k,a⟩
    · exact .inl ⟨⟨_,enter.mpr hj,g.near.mpr (by rw [inv]; exact e)⟩,a⟩
    · exact .inr ⟨fun ⟨j,hj,e⟩ => k ⟨_,mem.mp hj,g.near.mp e⟩,a⟩

theorem tile (p : n ∉ P) (h : Tile n s P A) :
    Tile n (rev n s) (back n P) (back n A) := by
  obtain ⟨live,l,r,L,V,sh,sp⟩ := h
  constructor
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact ⟨low (live k hk).1,fun e => (live k hk).2 (enter.mp e)⟩
  refine ⟨r,l,V,L,?_,?_⟩
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b,le,ri,u,v,e,j⟩ := sh k hk
    have lt : k<n := (live k hk).1
    have eq : f n k=n-1-k := ite_eq_left lt
    rw [eq]
    refine ⟨by omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · intro d hd
      unfold rev
      rw [show n-(n-1-k-d)=k+1+d by omega]; exact ri d hd
    · intro d hd
      unfold rev
      rw [show n-(n-1-k+1+d)=k-d by omega]; exact le d hd
    · intro d pos hd
      rw [mem,show f n (n-1-k-d)=k+d by unfold f; split <;> omega]
      exact v d pos hd
    · intro d pos hd
      rw [mem,show f n (n-1-k+d)=k-d by unfold f; split <;> omega]
      exact u d pos hd
    · intro pos
      rw [mem,show f n (n-1-k-r-1)=k+r+1 by unfold f; split <;> omega]
      exact j
    · rw [mem]
      by_cases lk : l<k
      · rw [show f n (n-1-k+l+1)=k-l-1 by unfold f; split <;> omega]; exact e lk
      · rw [show f n (n-1-k+l+1)=n by unfold f; split <;> omega]; exact p
  · intro i hi j hj lt
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    have a := (live k hk).1
    have b := (live m hm).1
    simp only [f,ite_eq_left a,ite_eq_left b] at lt ⊢
    have := sp m hm k hk (by omega)
    have := (sh k hk).2.1
    omega

theorem trace {p : ℕ} (tr : Trace n s G H J K x y z p q Z u v o i j w t) (ne : x≠y) :
    Trace n (rev n s) (back n G) (back n H) (back n J) (back n K) y x z q p Z v u o j i
      (flipRow n w) (flipRow n t) := by
  have g := (bundle tr).toRun
  have lim : ∀ i, w.live i → i<n := fun i hi => ((tr.second.live _).mp hi).1.1
  have lim' : ∀ i, t.live i → i<n := fun i hi => lim _ ((tr.third.live _).mp hi).1
  refine ⟨start.choice tr.first,?_,fun k _ => tr.fresh _ (by omega),tr.fy,tr.fx,
    fun k _ => tr.fresh2 _ (by omega),tr.diff,
    (nextRow (fun _ h => (tr.first.pair _ h).1)).rewrite (flip lim) tr.second,
    (flip lim).rewrite (flip lim') tr.third,(flip lim').choice tr.fourth⟩
  intro k hk a b
  left
  rw [mem]
  apply g.forced ne (low hk)
  · unfold rev at b; rw [show f n k=n-(k+1) by unfold f; split <;> omega]; exact b
  · unfold rev at a; rw [show f n k+1=n-k by unfold f; split <;> omega]; exact a
end Reflect

open Reflect in
theorem shared_right_four (tr : Trace n s G H J K x y z q y Z u v o i j w t)
    (ne : x ≠ y) (ext : Away x y z q) (yf : y ≠ Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  have a : n ∉ A := fun h => Nat.lt_irrefl _ (t1.live n h).1
  have b : n ∉ B := fun h => Nat.lt_irrefl _ (t2.live n h).1
  have c : n ∉ C := fun h => Nat.lt_irrefl _ (t3.live n h).1
  have t1' := tile (notMem_empty _) t1
  have t3' := tile (by simp [a,b]) t3
  have t4' := tile (by simp [a,b,c]) t4
  rw [show back n ∅=∅ by simp [back]] at t1'
  simp only [join] at t3' t4'
  have h := shared_left_four (trace tr ne) ne.symm ⟨ext.2.1,ext.1,ext.2.2⟩ yf
    t1' (tile a t2) t3' t4'
  simpa only [size] using h
end BPE.Four
