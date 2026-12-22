import ThreeMerges.Bound
namespace BPE
open Finset

/-- A partial rule in original coordinates. l,r are operand lengths minus one.
The spelling of the left operand is read backwards from the junction.
Permitting equal spellings with different histories enlarges the comparator. -/
structure Tile (n : ℕ) (s : ℕ → ℕ) (P A : Cuts) : Prop where
  live : ∀ i ∈ A, i < n ∧ i ∉ P
  spelling : ∃ (l r : ℕ) (u v : ℕ → ℕ),
    (∀ i ∈ A, l ≤ i ∧ i+r < n ∧
      (∀ d ≤ l, s (i-d) = u d) ∧ (∀ d ≤ r, s (i+1+d) = v d) ∧
      (∀ d, 0 < d → d ≤ l → i-d ∈ P) ∧ (∀ d, 0 < d → d ≤ r → i+d ∈ P) ∧
      (l < i → i-l-1 ∉ P) ∧ i+r+1 ∉ P) ∧
    (∀ i ∈ A, ∀ j ∈ A, i < j → i+1+r < j-l)

variable {n : ℕ} {s : ℕ → ℕ} {P A B C : Cuts}
theorem Tile.round (h : Tile n s P A) : Round n s P A := by
  obtain ⟨live,l,r,u,v,shape,sep⟩ := h
  constructor
  · refine ⟨u 0,v 0,fun i hi => ⟨(live i hi).1,?_,?_⟩⟩
    · exact (shape i hi).2.2.1 0 (by omega)
    · exact (shape i hi).2.2.2.1 0 (by omega)
  · exact fun i hi => (live i hi).2
  · intro i hi j hj lt
    have := sep i hi j hj lt
    exact ⟨i+r+1,by omega,by omega,(shape i hi).2.2.2.2.2.2.2⟩
  · by_cases a : l = 0
    · by_cases b : r = 0
      · subst l; subst r
        left
        intro i hi j hj
        obtain ⟨_,_,_,_,_,_,le,ri⟩ := shape i hi
        constructor
        · intro e; exact ri (by rw [show i+0+1=j by omega]; exact hj)
        · intro e; exact le (by omega) (by rw [show i-0-1=j by omega]; exact hj)
      · right; right
        refine ⟨v 1,fun i hi => ?_⟩
        obtain ⟨_,_,_,d,_,e,_⟩ := shape i hi
        exact ⟨e 1 (by omega) (by omega),d 1 (by omega)⟩
    · right; left
      refine ⟨u 1,fun i hi => ?_⟩
      obtain ⟨p,_,d,_,e,_⟩ := shape i hi
      exact ⟨by omega,e 1 (by omega) (by omega),d 1 (by omega)⟩

def Neighbors (w : Row) (i j : ℕ) :=
  w.live i ∧ w.live j ∧ i < j ∧ ¬Between w i j

/-- Scores are maxima over disjoint occurrences. -/
structure Choice (w : Row) (M : Cuts) (x y : ℕ) : Prop where
  pair : Color w M x y
  space : Spaced w M
  best : Cap w M.card

/-- The next row is indexed by the same original boundaries.
Only the names immediately beside a replacement change. -/
structure Rewrite (w t : Row) (M : Cuts) (p q Z : ℕ) : Prop where
  choice : Choice w M p q
  coherent : ∀ i j, Neighbors w i j → w.R i = w.L j
  live : ∀ i, t.live i ↔ w.live i ∧ i ∉ M
  before : ∀ i, t.live i → (∃ j ∈ M, Neighbors w j i) ∧ t.L i = Z ∨
    (¬∃ j ∈ M, Neighbors w j i) ∧ t.L i = w.L i
  after_ : ∀ i, t.live i → (∃ j ∈ M, Neighbors w i j) ∧ t.R i = Z ∨
    (¬∃ j ∈ M, Neighbors w i j) ∧ t.R i = w.R i

theorem Rewrite.step {w t : Row} {p q Z : ℕ} (h : Rewrite w t B p q Z) :
    Step w t B p q Z := by
  refine ⟨h.choice.pair,h.choice.space,h.live,?_,?_,?_⟩
  · intro i hi
    rcases h.before i hi with ⟨⟨j,m,near⟩,d⟩|⟨_,d⟩
    · exact .inr ⟨(h.coherent j i near).symm.trans (h.choice.pair j m).2.2,d⟩
    · exact .inl d
  · intro i hi
    rcases h.after_ i hi with ⟨⟨j,m,near⟩,d⟩|⟨_,d⟩
    · exact .inr ⟨(h.coherent i j near).trans (h.choice.pair j m).2.1,d⟩
    · exact .inl d
  · intro i j hi hj lt mid no
    obtain ⟨k,l,d,a⟩ := mid
    have rem (v) (iv : i < v) (vj : v < j) (hv : w.live v) : v ∈ B := by
      by_contra bad
      exact no ⟨v,iv,vj,(h.live v).mpr ⟨hv,bad⟩⟩
    have m := rem k l d a
    have unique (u v) (iu : i < u) (vj : v < j) (uv : u < v)
        (hu : u ∈ B) (hv : v ∈ B) : False := by
      obtain ⟨e,ue,ev,we⟩ := h.choice.space u hu v hv uv
      have me := rem e (by omega) (by omega) we
      -- Use the nearest selected cut to u by well-founded descent.
      suffices H : ∀ d : ℕ, ∀ f ∈ B, u < f → f < j → f ≤ d → False from H e e me ue (by omega) le_rfl
      intro d'
      induction d' with
      | zero => intro f _ _ _ _; omega
      | succ d' ih =>
        intro f mf uf fj fd
        obtain ⟨w',uw,wf,live⟩ := h.choice.space u hu f mf uf
        exact ih w' (rem w' (by omega) (by omega) live) uw (by omega) (by omega)
    have ik : Neighbors w i k := by
      refine ⟨((h.live i).mp hi).1,a,l,?_⟩
      rintro ⟨u,iu,uk,e⟩
      exact unique u k iu d uk (rem u iu (by omega) e) m
    have kj : Neighbors w k j := by
      refine ⟨a,((h.live j).mp hj).1,d,?_⟩
      rintro ⟨u,ku,uj,e⟩
      exact unique k u l uj ku m (rem u (by omega) uj e)
    exact ⟨(h.coherent i k ik).trans (h.choice.pair _ m).2.1,
      (h.coherent k j kj).symm.trans (h.choice.pair _ m).2.2⟩

/-- Three greedy choices vs three arbitrary parallel partial replacements.
There are n+1 symbols and n original gaps. The later choices may even pick
arbitrary maximum packs. Only the first scan requires left priority. -/
theorem greedy_three {G H J : Cuts} {x y z p q Z u v : ℕ} {w : Row}
    (first : Choice (input n s) G x y)
    (scan : ∀ i, i < n → s i = x → s (i+1) = y → i ∈ G ∨ (0 < i ∧ i-1 ∈ G))
    (fresh : ∀ i, i ≤ n → s i ≠ z) (fx : x ≠ z) (fy : y ≠ z)
    (second : Rewrite (after n s G z) w H p q Z)
    (third : Choice w J u v)
    (one : Tile n s ∅ A) (two : Tile n s A B) (three : Tile n s (A ∪ B) C) :
    7 * (A.card+B.card+C.card) ≤ 12 * (G.card+H.card+J.card) :=
  seven_twelfths (x:=x) (y:=y) (z:=z) (n:=n) (s:=s)
    ⟨first.best,first.pair,first.space,scan,fresh,fx,fy,
      second.choice.best,w,H,p,q,Z,second.step,third.best⟩
    ⟨one.round,two.round,three.round⟩
end BPE
