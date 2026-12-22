import FourMerges.Prefix
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}


theorem neighbors_change (h : Rewrite w t B x y z) (hi : t.live i) (hj : t.live j)
    (_lt : i<j) (mid : Between w i j) (no : ¬ Between t i j) :
    t.R i=z ∧ t.L j=z := by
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
    exact ⟨((h.after_ i hi).resolve_right (fun p => p.1 ⟨k,m,ik⟩)).2,
      ((h.before j hj).resolve_right (fun p => p.1 ⟨k,m,kj⟩)).2⟩

theorem cohere (h : Rewrite w t B x y z) (r : Neighbors t i j) : t.R i=t.L j := by
  obtain ⟨hi,hj,lt,no⟩ := r
  by_cases mid : Between w i j
  · have a := neighbors_change h hi hj lt mid no
    exact a.1.trans a.2.symm
  have a := (h.live _).mp hi
  have b := (h.live _).mp hj
  have k := h.coherent _ _ ⟨a.1,b.1,lt,mid⟩
  rcases h.after_ _ hi with ⟨⟨l,hl,_,m,e,p⟩,_⟩|⟨_,eq⟩
  · rcases lt_trichotomy l j with u|u|u
    · exact (mid ⟨l,e,u,m⟩).elim
    · exact (b.2 (u ▸ hl)).elim
    · exact (p ⟨j,lt,u,b.1⟩).elim
  rcases h.before _ hj with ⟨⟨l,hl,m,_,e,p⟩,_⟩|⟨_,eq'⟩
  · rcases lt_trichotomy l i with u|u|u
    · exact (p ⟨i,u,lt,a.1⟩).elim
    · exact (a.2 (u ▸ hl)).elim
    · exact (mid ⟨l,u,e,m⟩).elim
  exact eq.trans (k.trans eq'.symm)

theorem doubleCap (cap : Cap t d) (h : Color t A x y) : A.card ≤ 2*d := by
  classical
  let rank := fun i => (A.filter (fun k => k<i)).card
  have aux (S : Cuts) (sub : S ⊆ A)
      (par : ∀ i∈S, ∀ j∈S, i<j → rank i % 2 = rank j % 2) : S.card ≤ d := by
    apply cap _ x y (fun i hi => h i (sub hi))
    intro i hi j hj lt
    by_contra no
    have e : A.filter (fun k => k<j) = insert i (A.filter (fun k => k<i)) := by
      ext k
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hk,p⟩
        by_cases l : i<k
        · exact (no ⟨k,l,p,(h k hk).1⟩).elim
        by_cases eq : k=i
        · exact .inl eq
        exact .inr ⟨hk,by omega⟩
      · rintro (rfl|⟨m,r⟩)
        · exact ⟨sub hi,lt⟩
        · exact ⟨m,by omega⟩
    have q := par i hi j hj lt
    unfold rank at q
    rw [e,card_insert_of_notMem (by simp)] at q
    omega
  have a := aux (A.filter (fun i => rank i%2=0)) (filter_subset ..)
    (fun _ hi _ hj _ => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have b := aux (A.filter (fun i => ¬rank i%2=0)) (filter_subset ..)
    (fun _ hi _ hj _ => by have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2;omega)
  have := card_filter_add_card_filter_not (s:=A) (fun i => rank i%2=0)
  omega

def Size (f : ℕ → Prop) (n : ℕ) := ∀ (A : Cuts), (∀ i∈A, f i) → A.card ≤ n

theorem Size.plus {f g : ℕ → Prop} (a : Size f b) (m : Size g c) :
    Size (fun k => f k ∨ g k) (b+c) := by
  classical
  intro A h
  have s := a (A:=A.filter f) (fun i hi => (mem_filter.mp hi).2)
  have e := m (A:=A.filter (fun i => ¬f i)) (fun i hi =>
    (h i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2)
  have := card_filter_add_card_filter_not (s:=A) f
  omega

def Slot (t : Row) (x y k : ℕ) := t.live k ∧ t.L k=x ∧ t.R k=y
theorem slotCost (h : Rewrite w t B u v o) (cap : Cap t d) (x y : ℕ) :
    Size (Slot t x y) (if x=y then 2*d else d) := by
  intro A a
  split
  · exact doubleCap cap (show Color t A x y from a)
  rename_i ne
  apply cap _ x y a
  intro i hi j hj lt
  by_contra no
  have := cohere h ⟨(a i hi).1,(a j hj).1,lt,no⟩
  exact ne ((a j hj).2.1.symm.trans (this.symm.trans (a i hi).2.2))
end BPE.Four
