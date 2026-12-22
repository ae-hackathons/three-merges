import FourMerges.Shared
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

namespace Reflect
def rev (n : ℕ) (s : ℕ → ℕ) (i : ℕ) := s (n-i)
def f (n i : ℕ) := if i<n then n-1-i else i
theorem inv (n i) : f n (f n i) = i := by unfold f; (repeat' split) <;> omega
theorem low (h : i<n) : f n i < n := by unfold f; split <;> omega
def back (n : ℕ) (A : Cuts) := A.image (f n)
theorem size : (back n A).card = A.card := card_image_of_injective _
  (Function.LeftInverse.injective (inv n))
theorem mem : i ∈ back n A ↔ f n i ∈ A := by
  constructor
  · intro h; obtain ⟨k,hk,rfl⟩ := mem_image.mp h; rwa [inv]
  · intro h; exact mem_image.mpr ⟨_,h,inv ..⟩
theorem enter : f n i ∈ back n A ↔ i ∈ A := by rw [mem,inv]
theorem join : back n (A ∪ B) = back n A ∪ back n B := image_union .. 
structure Mirror (n : ℕ) (w t : Row) : Prop where
  lim : ∀ i, w.live i → i<n
  lim' : ∀ i, t.live i → i<n
  live : ∀ i, t.live i ↔ w.live (f n i)
  left : ∀ i, t.live i → t.L i = w.R (f n i)
  right : ∀ i, t.live i → t.R i = w.L (f n i)

def flipRow (n : ℕ) (w : Row) : Row :=
  ⟨fun i => w.live (f n i),fun i => w.R (f n i),fun i => w.L (f n i)⟩
theorem flip (a : ∀ i, w.live i → i<n) : Mirror n w (flipRow n w) := by
  refine ⟨a,?_,fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  intro i h
  have l := low (a _ h)
  rwa [inv] at l

theorem Mirror.symm (g : Mirror n w t) : Mirror n t w := by
  have u (i) : w.live i ↔ t.live (f n i) := by rw [g.live,inv]
  refine ⟨g.lim',g.lim,u,?_,?_⟩
  · intro i h; rw [g.right _ ((u i).mp h),inv]
  · intro i h; rw [g.left _ ((u i).mp h),inv]

theorem start : Mirror n (input n s) (input n (rev n s)) := by
  refine ⟨fun _ h => h,fun _ h => h,?_,?_,?_⟩
  · intro i; exact ⟨fun h => low h,fun h => by have a := low (show f n i<n from h); rwa [inv] at a⟩
  · intro i h; change i<n at h
    change s _ = s _; congr 1; unfold f; split <;> omega
  · intro i h; change i<n at h
    change s _ = s _; congr 1; unfold f; split <;> omega

theorem nextRow (lim : ∀ i ∈ G, i<n) :
    Mirror n (after n s G z) (after n (rev n s) (back n G) z) := by
  refine ⟨fun _ h => h.1,fun _ h => h.1,?_,?_,?_⟩
  · intro i; simp only [after,mem]; exact and_congr (by unfold f; split <;> omega) Iff.rfl
  · intro i h
    have a : i<n := h.1
    have p : (0<i ∧ i-1 ∈ back n G) ↔ f n i+1 ∈ G := by
      rw [mem]
      constructor
      · rintro ⟨l,k⟩; rwa [show f n i+1=f n (i-1) by unfold f; (repeat' split) <;> omega]
      · intro k; have := lim _ k
        have l : 0<i := by unfold f at this; split at this <;> omega
        exact ⟨l,by rwa [show f n (i-1)=f n i+1 by unfold f; (repeat' split) <;> omega]⟩
    simp only [after,p,rev,show n-i=f n i+1 by unfold f; split <;> omega]
  · intro i h
    have a : i<n := h.1
    have p : (i+1 ∈ back n G) ↔ 0<f n i ∧ f n i-1 ∈ G := by
      rw [mem]
      constructor
      · intro k; have := lim _ k
        have l : 0<f n i := by unfold f at *; split at this <;> split <;> omega
        exact ⟨l,by rwa [show f n i-1=f n (i+1) by unfold f at *; split at this <;> (repeat' split) <;> omega]⟩
      · rintro ⟨l,k⟩
        rwa [show f n (i+1)=f n i-1 by unfold f at *; split at l <;> (repeat' split) <;> omega]
    simp only [after,p,rev,show n-(i+1)=f n i by unfold f; split <;> omega]

theorem Mirror.between (g : Mirror n w t) (h : Between t i j) (hj : j<n) :
    Between w (f n j) (f n i) := by
  obtain ⟨k,a,b,c⟩ := h
  exact ⟨_,by unfold f; (repeat' split) <;> omega,
    by unfold f; (repeat' split) <;> omega,(g.live k).mp c⟩

theorem Mirror.pack (g : Mirror n w t) (col : Color t A x y) (sp : Spaced t A) :
    Color w (back n A) y x ∧ Spaced w (back n A) := by
  constructor
  · intro i h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨l,a,b⟩ := col k hk
    exact ⟨(g.live k).mp l,(g.right k l).symm.trans b,(g.left k l).symm.trans a⟩
  · intro i hi j hj lt
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    have a := g.lim' _ (col k hk).1
    have b := g.lim' _ (col m hm).1
    exact g.between (sp m hm k hk (by unfold f at lt; (repeat' split at lt) <;> omega)) a

theorem Mirror.choice (g : Mirror n w t) (a : Choice w A x y) :
    Choice t (back n A) y x := by
  obtain ⟨h,l⟩ := g.symm.pack a.pair a.space
  refine ⟨h,l,?_⟩
  intro S k m co sp
  obtain ⟨e,b'⟩ := g.pack co sp
  have := a.best _ _ _ e b'
  simp only [size] at this ⊢; exact this 
end Reflect
end BPE.Four
