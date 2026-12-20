import Init

/-!
The argument about two successive packings, in an arbitrary incidence system.
A family is a predicate on rows. The lists are indexed by natural numbers,
and only the indicated initial segment is ever used. For the paper take
the rows to be triples, the labels to be pairs, and 'hit' to be inclusion.
The small packing bound is an explicit hypothesis, not a new axiom.
-/
set_option autoImplicit false
namespace FivePoints

variable {α β : Type} (hit : α → β → Prop)

def Apart (x y : α) : Prop :=
  x ≠ y ∧ ∀ b, hit x b → hit y b → False

def Packs (A : α → Prop) (q : Nat → α) (m : Nat) : Prop :=
  (∀ i, i < m → A (q i)) ∧ ∀ i, i < m → ∀ j, j < m → i < j → Apart hit (q i) (q j)

def Bound (A : α → Prop) (p : Nat) : Prop :=
  ∀ j g, Packs hit A g j → j ≤ p

def Costs (A : α → Prop) (b : Nat) : Prop :=
  ∃ c : Nat → β, ∀ x, A x → ∃ j, j < b ∧ hit x (c j)

def Outside (A : α → Prop) (q : Nat → α) (m : Nat) (x : α) : Prop :=
  A x ∧ ∀ i, i < m → q i ≠ x

def Free (q : Nat → α) (m : Nat) (x : α) : Prop :=
  ∀ i, i < m → Apart hit (q i) x

def Leftover (A : α → Prop) (q : Nat → α) (m : Nat) (x : α) : Prop :=
  A x ∧ Free hit q m x

def Closed (A : α → Prop) (q : Nat → α) (m : Nat) (x : α) : Prop :=
  A x ∧ ¬ Free hit q m x

def Small (A : α → Prop) : Prop :=
  ∀ (T : α → Prop), (∀ x, T x → A x) →
    ∀ q, q ≤ 9 → Bound hit T q → Costs hit T (2*q)

def Hard (A : α → Prop) (p : Nat) : Prop :=
  ∀ q, Packs hit A q p → ¬ Costs hit (Outside A q p) (2*p)

def join {γ : Type} (f g : Nat → γ) (m i : Nat) : γ :=
  if i < m then f i else g (i-m)

variable {hit} {A T : α → Prop} {p m n b d : Nat} {f g : Nat → α}

theorem extendPacking (hf : Packs hit A f m)
    (hg : Packs hit (Leftover hit A f m) g n) :
    Packs hit A (join f g m) (m+n) := by
  constructor
  · intro i hi
    by_cases h : i < m
    · simpa only [join, if_pos h] using hf.1 i h
    · simpa only [join, if_neg h] using (hg.1 (i-m) (by omega)).1
  · intro i hi j hj hij
    by_cases h : j < m
    · have h' : i < m := by omega
      simpa only [join, if_pos h, if_pos h'] using hf.2 i h' j h hij
    · by_cases h' : i < m
      · simpa only [join, if_pos h', if_neg h] using (hg.1 (j-m) (by omega)).2 i h'
      · simpa only [join, if_neg h, if_neg h'] using
          hg.2 (i-m) (by omega) (j-m) (by omega) (by omega)

theorem buyBoth (h1 : Costs hit (Closed hit A f m) b)
    (h2 : Costs hit (Leftover hit A f m) d) : Costs hit A (b+d) := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨e, he⟩ := h2
  refine ⟨join c e b, ?_⟩
  intro x hx
  by_cases a : Free hit f m x
  · obtain ⟨j, hj, hj'⟩ := he x ⟨hx, a⟩
    refine ⟨b+j, by omega, ?_⟩
    simpa only [join, if_neg (show ¬ b+j < b by omega), Nat.add_sub_cancel_left] using hj'
  · obtain ⟨j, hj, hj'⟩ := hc x ⟨hx, a⟩
    exact ⟨j, by omega, by simpa only [join, if_pos hj] using hj'⟩

theorem twoSuccessive (hp : Bound hit A p) (hex : ∃ q, Packs hit A q p)
    (small : Small hit A) (hard : Hard hit A p) (hf : Packs hit A f m)
    (hm : p ≤ m+10) (pay : Costs hit (Closed hit A f m) (2*m+2)) :
    (∃ q, Packs hit A q p ∧ ∀ i, i < m → q i = f i) ∧
    (∀ q, Packs hit A q p → ∀ j, p ≤ j+9 → ∀ u, Packs hit (Outside A q p) u j →
        ¬ Costs hit (Closed hit (Outside A q p) u j) (2*j)) := by
  classical
  constructor
  · by_cases h : p = m
    · subst p
      exact ⟨f, hf, fun _ _ => rfl⟩
    · apply Classical.byContradiction
      intro hx
      have hmp := hp _ _ hf
      have hrest : Bound hit (Leftover hit A f m) (p-m-1) := by
        intro j g hg
        have hj := extendPacking hf hg
        have hle := hp _ _ hj
        have hne : m+j ≠ p := by
          intro heq
          rw [heq] at hj
          exact hx ⟨join f g m, hj, fun i hi => by simp only [join, if_pos hi]⟩
        omega
      have full := buyBoth pay (small _ (fun _ x => x.1) _ (by omega) hrest)
      rw [show 2*m+2+2*(p-m-1) = 2*p by omega] at full
      obtain ⟨q, hq⟩ := hex
      obtain ⟨c, hc⟩ := full
      exact hard q hq ⟨c, fun x a => hc x a.1⟩
  · intro q hq j hj u hu huC
    have lifted : ∀ {k v}, Packs hit (Outside A q p) v k → Packs hit A v k :=
      fun h => ⟨fun i hi => (h.1 i hi).1, h.2⟩
    have hjp := hp _ _ (lifted hu)
    have hrest : Bound hit (Leftover hit (Outside A q p) u j) (p-j) := by
      intro k v hv
      have := hp _ _ (lifted (extendPacking hu hv))
      omega
    have full := buyBoth huC (small _ (fun _ x => x.1.1) _ (by omega) hrest)
    rw [show 2*j+2*(p-j) = 2*p by omega] at full
    exact hard q hq full


/-- Start with a family and forbid any collection of labels. -/
def Residue (hit : α → β → Prop) (A T : α → Prop) : Prop :=
  ∃ D : β → Prop, ∀ x, T x ↔ A x ∧ ∀ b, D b → ¬ hit x b

theorem leftoverResidue (t : Residue hit A T) (every : ∀ x, A x → ∃ b, hit x b)
    (hf : Packs hit T f m) : Residue hit A (Leftover hit T f m) := by
  obtain ⟨D, hD⟩ := t
  refine ⟨fun b => D b ∨ ∃ i, i < m ∧ hit (f i) b, ?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨a, k⟩ := (hD x).mp h.1
    refine ⟨a, ?_⟩
    rintro b (d | ⟨i, hi, hbi⟩)
    · exact k b d
    · exact (h.2 i hi).2 b hbi
  · rintro ⟨a,k⟩
    refine ⟨(hD x).mpr ⟨a, fun b d => k b (Or.inl d)⟩, ?_⟩
    intro i hi
    have no : ∀ b, hit (f i) b → hit x b → False :=
      fun b t => k b (Or.inr ⟨i, hi, t⟩)
    refine ⟨?_, no⟩
    intro e
    obtain ⟨b,t⟩ := every _ ((hD _).mp (hf.1 i hi)).1
    exact no b t (e ▸ t)

/-- From a local closed-neighbourhood bound on each nonempty residue to
a global covering bound. No existence of a maximum packing is assumed. -/
theorem byResidues [Nonempty β] (r : Nat) (every : ∀ x, A x → ∃ b, hit x b)
    (step : ∀ S, Residue hit A S → (∃ x, S x) →
      ∃ k q, 0 < k ∧ Packs hit S q k ∧ Costs hit (Closed hit S q k) (r*k))
    (top : Bound hit A p) : Costs hit A (r*p) := by
  suffices ∀ n S, Residue hit A S → Bound hit S n → Costs hit S (r*n) from
    this p A ⟨fun _ => False, fun _ => ⟨fun a => ⟨a, fun _ h => False.elim h⟩, And.left⟩⟩ top
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hS hs
    by_cases h : ∃ x, S x
    · obtain ⟨k,q,hk,hq,hc⟩ := step S hS h
      have k_le := hs _ _ hq
      have u : Bound hit (Leftover hit S q k) (n-k) := by
        intro j v hv
        have := hs _ _ (extendPacking hq hv)
        omega
      have full := buyBoth hc (ih (n-k) (by omega) _ (leftoverResidue hS every hq) u)
      rw [← Nat.mul_add, Nat.add_sub_of_le k_le] at full
      exact full
    · exact ⟨fun _ => Classical.choice ‹Nonempty β›, fun x a => False.elim (h ⟨x,a⟩)⟩

/-- Labels in the projected system lift to labels in the original one.
On two distinct rows through the centre, lack of a common projected
label implies lack of a common label. All contacts with rows outside
the projection use the one opposite label of the selected row. -/
theorem liftProjection {γ : Type} (proj : α → γ → Prop) (up : γ → β) (opp : α → β)
    (inside : ∀ x, T x → A x)
    (raise : ∀ x, T x → ∀ c, proj x c → hit x (up c))
    (sep : ∀ x, T x → ∀ y, T y → Apart proj x y → Apart hit x y)
    (out : ∀ x, T x → ∀ y, A y → ¬ T y → ¬ Apart hit x y → hit y (opp x))
    (own : ∀ x, T x → hit x (opp x))
    (hf : Packs proj T f m)
    (weak : Costs proj (Outside (Closed proj T f m) f m) (2*m)) :
    Packs hit A f m ∧ Costs hit (Closed hit A f m) (3*m) := by
  classical
  refine ⟨⟨fun i a => inside _ (hf.1 i a), fun i a j b h =>
    sep _ (hf.1 i a) _ (hf.1 j b) (hf.2 i a j b h)⟩, ?_⟩
  obtain ⟨c,hc⟩ := weak
  refine ⟨join (opp ∘ f) (up ∘ c) m, ?_⟩
  intro y hy
  have pay : ∀ i, i < m → hit y (opp (f i)) →
      ∃ j, j < 3*m ∧ hit y (join (opp ∘ f) (up ∘ c) m j) :=
    fun i a b => ⟨i, by omega, by simpa only [join, if_pos a, Function.comp_apply] using b⟩
  by_cases t : T y
  · by_cases s : ∃ i, i < m ∧ f i = y
    · obtain ⟨i,hi,e⟩ := s
      exact pay i hi (e ▸ own _ (hf.1 i hi))
    · have hnot : ¬ Free proj f m y := by
        intro a
        exact hy.2 (fun i h => sep _ (hf.1 i h) _ t (a i h))
      obtain ⟨j,hj,b⟩ := hc y ⟨⟨t,hnot⟩, fun i h e => s ⟨i,h,e⟩⟩
      refine ⟨m+j, by omega, ?_⟩
      simpa only [join, if_neg (show ¬ m+j < m by omega), Nat.add_sub_cancel_left,
        Function.comp_apply] using raise _ t _ b
  · apply Classical.byContradiction
    intro no
    apply hy.2
    intro i a
    apply Classical.byContradiction
    exact fun bad => no (pay i a (out _ (hf.1 i a) _ hy.1 t bad))

#print axioms twoSuccessive
#print axioms leftoverResidue
#print axioms byResidues
#print axioms liftProjection
end FivePoints
