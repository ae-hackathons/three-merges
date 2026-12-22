import FourMerges.Optimal
import FourMerges.Four

namespace BPE.Four.Certificate
open Finset
variable {n : ℕ} {w : Row} {A P : Cuts} {x y z : ℕ} {s : ℕ → ℕ}

theorem checkChoice [DecidablePred w.live]
    (bounded : ∀ k, w.live k → k<n)
    (pair : ∀ i∈A, w.live i ∧ w.L i=x ∧ w.R i=y)
    (space : ∀ i∈A, ∀ j∈A, i<j → i+1<j ∧ w.live (i+1))
    (cap : ∀ i∈range n, w.live i →
      ((range n).filter (fun j => w.live j ∧ w.L j=w.L i ∧ w.R j=w.R i)).card≤A.card) :
    Choice w A x y := by
  refine ⟨pair,fun i h j k lt => ⟨i+1,by omega,space i h j k lt⟩,?_⟩
  intro S l r c _
  by_cases e : S=∅
  · simp [e]
  obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr e
  obtain ⟨hi,a,b⟩ := c i h
  apply le_trans _ (cap i (mem_range.mpr (bounded _ hi)) hi)
  apply card_le_card
  intro j hj
  obtain ⟨m,u,v⟩ := c j hj
  exact mem_filter.mpr ⟨mem_range.mpr (bounded _ m),m,u.trans a.symm,v.trans b.symm⟩

def advance (w : Row) (A : Cuts) (z : ℕ) : Row :=
  ⟨fun i => w.live i ∧ i∉A,fun i => if 0<i ∧ i-1∈A then z else w.L i,
    fun i => if i+1∈A then z else w.R i⟩

theorem checkRewrite (bounded : ∀ k, w.live k → k<n)
    (choice : Choice w A x y)
    (next : ∀ i∈A, w.live (i+1) ∧ (0<i → w.live (i-1)))
    (co : ∀ i∈range n, ∀ j∈range n, i<j → w.live i → w.live j →
      w.R i=w.L j ∨ ∃ k∈range n, i<k ∧ k<j ∧ w.live k) :
    Rewrite w (advance w A z) A x y z := by
  refine ⟨choice,?_,fun _ => Iff.rfl,?_,?_⟩
  · rintro i j ⟨l,r,h,e⟩
    rcases co i (mem_range.mpr (bounded _ l)) j (mem_range.mpr (bounded _ r)) h l r with p|⟨k,_,q⟩
    · exact p
    exact (e ⟨k,q⟩).elim
  · intro i hi
    by_cases b : 0<i ∧ i-1∈A
    · exact .inl ⟨⟨i-1,b.2,(choice.pair _ b.2).1,hi.1,by omega,by rintro ⟨_,_,_,_⟩;omega⟩,
        ite_eq_left b⟩
    refine .inr ⟨?_,ite_eq_right b⟩
    rintro ⟨j,m,_,_,lt,no⟩
    have : j+1=i := by
      by_contra h;exact no ⟨j+1,by omega,by omega,(next _ m).1⟩
    exact b ⟨by omega,by rwa [show i-1=j by omega]⟩
  intro i hi
  by_cases b : i+1∈A
  · exact .inl ⟨⟨i+1,b,hi.1,(choice.pair _ b).1,by omega,by rintro ⟨_,_,_,_⟩;omega⟩,
      ite_eq_left b⟩
  refine .inr ⟨?_,ite_eq_right b⟩
  rintro ⟨j,m,_,_,lt,no⟩
  have : i+1=j := by
    by_contra h;exact no ⟨j-1,by omega,by omega,(next _ m).2 (by omega)⟩
  exact b (by rwa [this])

theorem checkTile (h : ∀ i∈A, i<n ∧ i∉P ∧ s i=x ∧ s (i+1)=y ∧
    (0<i → i-1∉P) ∧ i+1∉P)
    (sp : ∀ i∈A, ∀ j∈A, i<j → i+1<j) : Tile n s P A := by
  refine ⟨fun i hi => ⟨(h _ hi).1,(h _ hi).2.1⟩,0,0,fun _ => x,fun _ => y,?_,by simpa⟩
  intro i hi
  obtain ⟨a,_,b,c,d,e⟩ := h i hi
  simp [a,b,c,e]
  exact ⟨by intro;omega,by intro;omega,d⟩

def letters (k : ℕ) := (sample4[k]?.getD '*').toNat
def G : Cuts := {13,20,25,32}
def H : Cuts := {11,27}
def J : Cuts := {18,34}
def K : Cuts := {0}
def A₁ : Cuts := {0,10,14,26}
def A₂ : Cuts := {5,17,21,33}
def A₃ : Cuts := {7,12,24,28}
def A₄ : Cuts := {2,19,31,35}
def w₀ := input 36 letters
def w₁ := after 36 letters G 'X'.toNat
def w₂ := advance w₁ H 'Y'.toNat
def w₃ := advance w₂ J 'Z'.toNat

instance : DecidablePred w₀.live := fun i => inferInstanceAs (Decidable (i<36))
instance : DecidablePred w₁.live := fun i => inferInstanceAs (Decidable (i<36 ∧ i∉G))
instance : DecidablePred w₂.live := fun i => inferInstanceAs (Decidable (w₁.live i ∧ i∉H))
instance : DecidablePred w₃.live := fun i => inferInstanceAs (Decidable (w₂.live i ∧ i∉J))

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem first : Choice w₀ G 'a'.toNat 'a'.toNat :=
  checkChoice (n:=36) (fun _ h => h) (by decide +kernel) (by decide +kernel) (by decide +kernel)



theorem second : Choice w₁ H 'b'.toNat 'b'.toNat :=
  checkChoice (n:=36) (fun _ h => h.1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem third : Choice w₂ J 'c'.toNat 'c'.toNat :=
  checkChoice (n:=36) (fun _ h => h.1.1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fourth : Choice w₃ K 'a'.toNat 'b'.toNat :=
  checkChoice (n:=36) (fun _ h => h.1.1.1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rowTwo : Rewrite w₁ w₂ H 'b'.toNat 'b'.toNat 'Y'.toNat :=
  checkRewrite (n:=36) (w:=w₁) (z:='Y'.toNat) (fun _ h => h.1) second
    (by decide +kernel) (by decide +kernel)
theorem rowThree : Rewrite w₂ w₃ J 'c'.toNat 'c'.toNat 'Z'.toNat :=
  checkRewrite (n:=36) (w:=w₂) (z:='Z'.toNat) (fun _ h => h.1.1) third
    (by decide +kernel) (by decide +kernel)

theorem greedy : Trace 36 letters G H J K 'a'.toNat 'a'.toNat 'X'.toNat 'b'.toNat 'b'.toNat
    'Y'.toNat 'c'.toNat 'c'.toNat 'Z'.toNat 'a'.toNat 'b'.toNat w₂ w₃ := by
  refine ⟨first,?_,?_,by decide,by decide,?_,by decide,rowTwo,rowThree,fourth⟩
  · have scan : ∀ i∈range 36, letters i='a'.toNat → letters (i+1)='a'.toNat → i∈G := by decide +kernel
    exact fun i h a b => .inl (scan i (mem_range.mpr h) a b)
  · have f : ∀ i∈range 37, letters i≠'X'.toNat := by decide +kernel
    exact fun i h => f i (mem_range.mpr (by omega))
  · have f : ∀ i∈range 37, letters i≠'Y'.toNat := by decide +kernel
    exact fun i h => f i (mem_range.mpr (by omega))

theorem competitor : Tile 36 letters ∅ A₁ ∧ Tile 36 letters A₁ A₂ ∧
    Tile 36 letters (A₁ ∪ A₂) A₃ ∧ Tile 36 letters (A₁ ∪ A₂ ∪ A₃) A₄ :=
  ⟨checkTile (x:='a'.toNat) (y:='b'.toNat) (by decide +kernel) (by decide +kernel),
   checkTile (x:='a'.toNat) (y:='c'.toNat) (by decide +kernel) (by decide +kernel),
   checkTile (x:='b'.toNat) (y:='a'.toNat) (by decide +kernel) (by decide +kernel),
   checkTile (x:='c'.toNat) (y:='a'.toNat) (by decide +kernel) (by decide +kernel)⟩

theorem scores : G.card+H.card+J.card+K.card = 9 ∧ A₁.card+A₂.card+A₃.card+A₄.card = 16 := by
  decide +kernel
end BPE.Four.Certificate

