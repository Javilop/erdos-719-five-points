import Init

/-!
Two roots in section 3 of Point transversals and covers of tetrahedra.
This file proves the local coverage implication, without assuming that
any particular assignment passes the search. Colours and external
vertices have separate types. The two roots are indexed by Bool.
-/
set_option autoImplicit false
namespace FivePoints.Payments
variable {C V : Type}

/-- There are two different available choices, or all choices are
    the same colour and this colour is outside the forbidden set.
    No enumeration order or bound on the number of colours is needed. -/
theorem mask_iff (I J bad : C → Prop) (hi : ∃ i, I i) (hj : ∃ j, J j) :
    (∃ i j, I i ∧ J j ∧ (i = j → ¬ bad i)) ↔
    (∃ i j, (I i ∨ J i) ∧ (I j ∨ J j) ∧ i ≠ j) ∨
    (∀ i, I i ∨ J i → ¬ bad i) := by
  constructor
  · rintro ⟨i,j,hI,hJ,h⟩
    by_cases v : ∃ i j, (I i ∨ J i) ∧ (I j ∨ J j) ∧ i ≠ j
    · exact Or.inl v
    right
    intro x hx
    have same : i = j := by
      apply Classical.byContradiction
      intro hn
      exact v ⟨i,j,.inl hI,.inr hJ,hn⟩
    have eq : i = x := by
      apply Classical.byContradiction
      intro hn
      exact v ⟨i,x,.inl hI,hx,hn⟩
    exact eq ▸ h same
  · obtain ⟨i,hI⟩ := hi
    obtain ⟨j,hJ⟩ := hj
    intro h
    by_cases he : i = j
    · subst j
      rcases h with ⟨x,y,hx,hy,hxy⟩ | h
      · have use : ∀ a, (I a ∨ J a) → a ≠ i →
            ∃ b d, I b ∧ J d ∧ (b = d → ¬ bad b) := by
          intro a ha hn
          rcases ha with l|r
          · exact ⟨a,i,l,hJ, fun e => (hn e).elim⟩
          · exact ⟨i,a,hI,r, fun e => (hn e.symm).elim⟩
        by_cases e : x = i
        · exact use y hy (fun e' => hxy (e.trans e'.symm))
        · exact use x hx e
      · exact ⟨i,i,hI,hJ,fun _ => h i (.inl hI)⟩
    · exact ⟨i,j,hI,hJ,fun e => (he e).elim⟩

/-- Only the pair kinds incident to a selected triple need a name. -/
inductive Face (C V : Type)
  | roots
  | active (r : Bool) (i : C)
  | spoke (r : Bool) (v : V)
  | opposite (v : V) (i : C)
  | colours (i j : C)
  | exterior (v w : V)

abbrev Row (C V : Type) := Face C V → Prop

def common (i : C) : Row C V :=
  fun p => p = .roots ∨ p = .active false i ∨ p = .active true i

def outer (r : Bool) (v : V) (i : C) : Row C V :=
  fun p => p = .spoke r v ∨ p = .active r i ∨ p = .opposite v i

def mixed (r : Bool) (i j : C) : Row C V :=
  fun p => p = .active r i ∨ p = .active r j ∨ p = .colours i j

structure Plan (C V : Type) where
  active : Bool → C → Prop
  atBoth : C → Prop
  slot : Bool → V → C → Prop
  commonFirst : C
  commonSecond : C
  first : Bool → V → C
  second : Bool → V → C
  omitted : Bool → C

variable (d : Plan C V)

/-- Conditions on the chosen common edge and the external slots. If
    there is no common edge the hypotheses about it are vacuous. -/
structure Pass (d : Plan C V) : Prop where
  bothActive : ∀ i, d.atBoth i → ∀ r, d.active r i
  slotActive : ∀ r v i, d.slot r v i → d.active r i
  changeCommon : (∃ i, d.atBoth i) → d.commonSecond ≠ d.commonFirst
  chooseCommon : (∃ i, d.atBoth i) → d.atBoth d.commonSecond
  change : ∀ r v i, d.slot r v i → d.second r v ≠ d.first r v
  equalOmissions : ∀ i, d.atBoth i → d.omitted false = i → d.omitted true = i →
    i = d.commonFirst
  externalTest : ∀ r v i, d.slot r v i → d.omitted r = i →
    i = d.first r v ∨ i = d.second r v ∨
    ((∃ a, d.slot (!r) v a) ∧ i = d.second (!r) v)

/-- All possible rows at the roots and an arbitrary row missing both
    roots. In the last case only its incidences away from the roots can
    be relevant. -/
inductive Legal (d : Plan C V) : Row C V → Prop
  | both (i : C) (h : d.atBoth i) : Legal d (common i)
  | single (r : Bool) (v : V) (i : C) (h : d.slot r v i) : Legal d (outer r v i)
  | two (r : Bool) (i j : C) (ne : i ≠ j)
      (a : d.active r i) (b : d.active r j) : Legal d (mixed r i j)
  | away (x : Row C V) (hr : ¬ x .roots)
      (ha : ∀ r i, ¬ x (.active r i))
      (hs : ∀ r v, ¬ x (.spoke r v)) : Legal d x

inductive Selected (d : Plan C V) : Row C V → Prop
  | both (h : ∃ i, d.atBoth i) : Selected d (common d.commonSecond)
  | single (r : Bool) (v : V) (h : ∃ i, d.slot r v i) :
      Selected d (outer r v (d.second r v))

/-- The extension of the first packing removes at least these triples. -/
def Remains (d : Plan C V) (x : Row C V) : Prop :=
  ((∃ i, d.atBoth i) → x ≠ common d.commonFirst) ∧
  ∀ r v, (∃ i, d.slot r v i) → x ≠ outer r v (d.first r v)

/-- Edgewise change of colour excludes every first-round choice. -/
theorem packing_remaining (ok : Pass d) {x : Row C V} (hx : Selected d x) :
    Remains d x := by
  cases hx with
  | both h =>
    constructor
    · intro _ e
      have u : common d.commonFirst (.active false d.commonSecond : Face C V) := by
        rw [← e]
        exact .inr (.inl rfl)
      simp [common] at u
      exact ok.changeCommon h u
    · intro r v _ e
      have u : outer r v (d.first r v) (.roots : Face C V) := by
        rw [← e]
        exact .inl rfl
      simp [outer] at u
  | single r v h =>
    constructor
    · intro _ e
      have u : common d.commonFirst (.spoke r v : Face C V) := by
        rw [← e]
        exact .inl rfl
      simp [common] at u
    · intro s w _ e
      have u : outer s w (d.first s w) (.spoke r v : Face C V) := by
        rw [← e]
        exact .inl rfl
      simp [outer] at u
      obtain ⟨rfl,rfl⟩ := u
      have b : outer r v (d.first r v) (.active r (d.second r v) : Face C V) := by
        rw [← e]
        exact .inr (.inl rfl)
      simp [outer] at b
      obtain ⟨i,hi⟩ := h
      exact ok.change r v i hi b

inductive Bought (d : Plan C V) : Face C V → Prop
  | kept (r : Bool) (i : C) (a : d.active r i) (h : d.omitted r ≠ i) :
      Bought d (.active r i)
  | second (r : Bool) (v : V) (h : ∃ i, d.slot r v i) :
      Bought d (.opposite v (d.second r v))

def Covered (d : Plan C V) (x : Row C V) : Prop := ∃ p, x p ∧ Bought d p

theorem common_paid (ok : Pass d) {i : C} (h : d.atBoth i)
    (ne : i ≠ d.commonFirst) : Covered d (common i) := by
  by_cases left : d.omitted false = i
  · have right : d.omitted true ≠ i := fun e => ne (ok.equalOmissions i h left e)
    exact ⟨_, .inr (.inr rfl), .kept true i (ok.bothActive i h true) right⟩
  · exact ⟨_, .inr (.inl rfl), .kept false i (ok.bothActive i h false) left⟩

/-- This includes the second packing. In particular its common triple
    is paid even though there is no opposite-pair purchase for that edge. -/
theorem packing_paid (ok : Pass d) {x : Row C V} (hx : Selected d x) :
    Covered d x := by
  cases hx with
  | both h => exact common_paid d ok (ok.chooseCommon h) (ok.changeCommon h)
  | single r v h => exact ⟨_, .inr (.inr rfl), .second r v h⟩

theorem touches_paid (ok : Pass d) {x y : Row C V} (hx : Legal d x)
    (left : Remains d x) (hy : Selected d y) (meet : ∃ p, x p ∧ y p) :
    Covered d x := by
  cases hx with
  | both i h =>
    exact common_paid d ok h (fun e => left.1 ⟨i,h⟩ (congrArg common e))
  | single r v i h =>
    by_cases eq : d.omitted r = i
    · rcases ok.externalTest r v i h eq with first | second | ⟨other,shared⟩
      · exact (left.2 r v ⟨i,h⟩ (congrArg (outer r v) first)).elim
      · exact ⟨_, .inr (.inr (congrArg (Face.opposite v) second.symm)), .second r v ⟨i,h⟩⟩
      · exact ⟨_, .inr (.inr (congrArg (Face.opposite v) shared.symm)), .second (!r) v other⟩
    · exact ⟨_, .inr (.inl rfl), .kept r i (ok.slotActive r v i h) eq⟩
  | two r i j ne a b =>
    by_cases eq : d.omitted r = i
    · exact ⟨_, .inr (.inl rfl), .kept r j b (fun e => ne (eq.symm.trans e))⟩
    · exact ⟨_, .inl rfl, .kept r i a eq⟩
  | away x hr ha hs =>
    obtain ⟨p,hp,hq⟩ := meet
    cases hy with
    | both _ =>
      rcases hq with e|e|e <;> subst p
      · exact (hr hp).elim
      · exact (ha _ _ hp).elim
      · exact (ha _ _ hp).elim
    | single r v h =>
      rcases hq with e|e|e <;> subst p
      · exact (hs _ _ hp).elim
      · exact (ha _ _ hp).elim
      · exact ⟨_,hp,.second r v h⟩

theorem closed_paid (ok : Pass d) {x : Row C V}
    (h : Selected d x ∨ (Legal d x ∧ Remains d x ∧
      ∃ y, Selected d y ∧ ∃ p, x p ∧ y p)) : Covered d x := by
  rcases h with m | ⟨a,b,y,c,e⟩
  · exact packing_paid d ok m
  · exact touches_paid d ok a b c e

#print axioms mask_iff
#print axioms common_paid
#print axioms packing_remaining
#print axioms packing_paid
#print axioms touches_paid
#print axioms closed_paid
end FivePoints.Payments
