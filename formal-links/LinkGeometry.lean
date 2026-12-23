module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Card

public section

/-!
Shared link implication for the five-point and disjoint tetrahedra arguments.
A weak reduction in a point link yields a closed-neighborhood reduction upstairs.
-/
namespace LinkReduction
open Finset
abbrev Row (α : Type*) := Finset α
variable {α : Type*} [DecidableEq α]

def link (x : α) (F : Finset (Row α)) : Finset (Row α) :=
  (F.filter (fun t => x ∈ t)).image (fun t => t.erase x)

def touch (k : ℕ) (u v : Row α) : Prop := k ≤ (u ∩ v).card + 1
def pack (k : ℕ) (M : Finset (Row α)) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, touch k u v → u = v

def hits (C : Finset (Row α)) (u : Row α) : Prop := ∃ g ∈ C, g ⊆ u

/-- closed = false allows the packing itself to go unpaid. -/
def Reduction (closed : Bool) (k : ℕ) (F : Finset (Row α)) : Prop :=
  ∃ M C : Finset (Row α), M.Nonempty ∧ M ⊆ F ∧ pack k M ∧
    (∀ g ∈ C, g.card + 1 = k) ∧ C.card ≤ M.card * (k - 1) ∧
    ∀ v ∈ F, (closed = true ∨ v ∉ M) → (∃ u ∈ M, touch k v u) → hits C v

variable {F : Finset (Row α)} {k : ℕ} {u v : Row α} {x : α}

theorem inLink (h : u ∈ link x F) : x ∉ u ∧ insert x u ∈ F := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp h
  obtain ⟨hf, hx⟩ := mem_filter.mp ht
  exact ⟨notMem_erase _ _, by rwa [insert_erase hx]⟩

theorem sizeLink (h : ∀ t ∈ F, t.card = k + 1) (u) (hu : u ∈ link x F) : u.card = k := by
  have hc := h _ (inLink hu).2
  rw [card_insert_of_notMem (inLink hu).1] at hc
  omega

private theorem down (h : x ∉ u) (ct : touch (k + 1) (insert x v) (insert x u)) :
    touch k v u := by
  have hs : insert x v ∩ insert x u = insert x (v ∩ u) := by
    ext y
    by_cases hy : y = x <;> simp [hy]
  have hn : x ∉ v ∩ u := fun hh => h (mem_inter.mp hh).2
  unfold touch at *
  rw [hs, card_insert_of_notMem hn] at ct
  omega

theorem lift (x : α) (hk : 1 ≤ k) (size : ∀ t ∈ F, t.card = k + 1)
    (red : Reduction false k (link x F)) : Reduction true (k+1) F := by
  obtain ⟨M,C,hm,sub,pk,faces,cost,cov⟩ := red
  let N := M.image (fun t => insert x t)
  let B := C.filter (fun g => x ∉ g)
  let A := M ∪ B.image (fun g => insert x g)
  have old (u) (hu : u ∈ M) := inLink (sub hu)
  have msize (u) (hu : u ∈ M) := sizeLink size _ (sub hu)
  have inj : Set.InjOn (fun t : Row α => insert x t) ↑M := by
    intro v hv w hw he
    have hh := congrArg (fun t : Row α => t.erase x) he
    simpa only [erase_insert (old v hv).1, erase_insert (old w hw).1] using hh
  have count : N.card = M.card := card_image_iff.mpr inj
  refine ⟨N, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hm
    exact ⟨_, mem_image_of_mem _ ht⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    exact (old u hu).2
  · intro v hv w hw ct
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
    exact congrArg (insert x) (pk _ hs _ ht (down (old _ ht).1 ct))
  · intro g hg
    rcases mem_union.mp hg with hm | hb
    · rw [msize g hm]
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
    obtain ⟨hc, hx⟩ := mem_filter.mp hq
    rw [card_insert_of_notMem hx, faces q hc]
  · have hb : B.card ≤ C.card := card_filter_le _ _
    have hi : (B.image (fun g => insert x g)).card ≤ B.card := card_image_le
    have h := card_union_le M (B.image (fun g => insert x g))
    rw [count, Nat.add_sub_cancel]
    have eq : M.card * (k-1) + M.card = M.card * k := by
      rw [← Nat.mul_succ, show (k-1).succ = k by omega]
    unfold A
    omega
  · intro t ht _
    rintro ⟨p,hp,ctp⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    by_cases hx : x ∈ t
    · have htl : t.erase x ∈ link x F := mem_image.mpr ⟨t, mem_filter.mpr ⟨ht,hx⟩, rfl⟩
      by_cases h : t.erase x ∈ M
      · exact ⟨_, mem_union_left _ h, erase_subset _ _⟩
      have ct : touch k (t.erase x) u := down (old _ hu).1 (by rwa [insert_erase hx])
      obtain ⟨g, hg, gs⟩ := cov _ htl (Or.inr h) ⟨u, hu, ct⟩
      have hb : g ∈ B := mem_filter.mpr ⟨hg, fun h' => notMem_erase _ _ (gs h')⟩
      exact ⟨_, mem_union_right _ (mem_image_of_mem _ hb), insert_subset hx
        (gs.trans (erase_subset _ _))⟩
    have hs : t ∩ insert x u ⊆ u := by
      intro y hy
      obtain ⟨yt, yi⟩ := mem_inter.mp hy
      rcases mem_insert.mp yi with rfl | ym
      · exact False.elim (hx yt)
      exact ym
    unfold touch at ctp
    have he := eq_of_subset_of_card_le hs (by rw [msize u hu]; omega)
    exact ⟨u, mem_union_left _ hu, he ▸ (inter_subset_left : t ∩ insert x u ⊆ t)⟩

theorem weaken (red : Reduction true k F) : Reduction false k F := by
  obtain ⟨M,C,hm,sub,pk,faces,cost,cov⟩ := red
  exact ⟨M,C,hm,sub,pk,faces,cost,fun v hv _ => cov v hv (Or.inl rfl)⟩

/-- In particular, a weak matching payment in a pair link supplies
a reduction of the full closed neighborhood of tetrahedra. -/
theorem pairLink (x y : α) (size : ∀ t ∈ F, t.card = 4)
    (red : Reduction false 2 (link y (link x F))) : Reduction true 4 F :=
  lift x (by decide : 1 ≤ 3) size
    (weaken (lift y (by decide : 1 ≤ 2) (sizeLink size) red))

end LinkReduction

/-!
Strict expansion and the tight independent-set test on active graph links.
The object reduced is the family of actual edges, using the reduction defined above.
-/
namespace LinkReduction
open Finset
variable {α : Type*} [DecidableEq α] {G : Finset (Row α)} {N : α → Finset α}
  {I : Finset α}

def Independent (N : α → Finset α) (I : Finset α) : Prop :=
  ∀ x ∈ I, ∀ y ∈ N x, y ∉ I

private theorem incident (size : ∀ e ∈ G, e.card = 2)
    (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    {t : Row α} (ht : t ∈ G) {x : α} (hx : x ∈ t) :
    ∃ y ∈ N x, t = {x,y} := by
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (size t ht)
  rcases mem_insert.mp hx with rfl | h
  · exact ⟨_, (adj _ _).mpr ht, rfl⟩
  have he := mem_singleton.mp h
  subst v
  exact ⟨_, (adj _ _).mpr (by rwa [pair_comm]), pair_comm _ _⟩

private theorem hallOn (I : Finset α) (A : α → Finset α)
    (h : ∀ S ⊆ I, S.card ≤ (S.biUnion A).card) :
    ∃ f : I → α, Function.Injective f ∧ ∀ x : I, f x ∈ A x := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun x : I => A x)).mp
  intro T
  have hs : T.image Subtype.val ⊆ I := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  have he : (T.image Subtype.val).biUnion A = T.biUnion (fun x : I => A x) := by
    ext x
    simp
  simpa only [he,card_image_of_injective T Subtype.val_injective] using h _ hs

private theorem merged (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    {R : Finset (Row α)} (sub : R ⊆ G) (prior : pack 2 R)
    (hi : 0 < I.card + R.card) (ind : Independent N I)
    (f : I → α) (inj : Function.Injective f) (hf : ∀ x : I, f x ∈ N x)
    (sep : ∀ t ∈ R, ∀ x : I, x.val ∉ t ∧ f x ∉ t)
    (B : Finset α) (hb : B.card ≤ I.card + R.card)
    (paid : ∀ t ∈ G, t ∉ R → ∀ e ∈ R, touch 2 t e → ∃ z ∈ B, z ∈ t)
    (pay : ∀ t ∈ G, ∀ x : I, (x.val ∈ t ∨ f x ∈ t) →
      t = {x.val, f x} ∨ ∃ y ∈ B, y ∈ t) :
    Reduction false 2 G := by
  let p := fun x : I => ({x.val,f x} : Row α)
  let M := I.attach.image p
  let C := B.image (fun z => ({z} : Row α))
  have inM (x : I) : p x ∈ M := mem_image_of_mem _ (mem_attach _ x)
  have out (x : I) := ind _ x.property _ (hf x)
  have unique (x y : I) (z : α) (hz : z ∈ p x) (hz' : z ∈ p y) : x = y := by
    simp only [p,mem_insert,mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    · exact Subtype.ext h
    · exact False.elim (out y (h ▸ x.property))
    · exact False.elim (out x (h.symm ▸ y.property))
    · exact inj h
  have hp : Function.Injective p := by
    intro x y he
    exact unique x y x.val (mem_insert_self _ _) (he ▸ mem_insert_self _ _)
  have count : M.card = I.card := (card_image_of_injective _ hp).trans card_attach
  have dis : Disjoint M R := by
    refine disjoint_left.mpr ?_
    intro t ht hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact (sep _ hr x).1 (mem_insert_self _ _)
  have both : (M ∪ R).card = I.card + R.card := by rw [card_union_of_disjoint dis,count]
  have apart (u) (hu : u ∈ M) (v) (hv : v ∈ R) (ct : touch 2 u v) : False := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    unfold touch at ct
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (p x ∩ v).card)
    obtain ⟨zu,zv⟩ := mem_inter.mp hz
    simp only [p,mem_insert,mem_singleton] at zu
    rcases zu with rfl | rfl
    · exact (sep _ hv x).1 zv
    exact (sep _ hv x).2 zv
  refine ⟨M ∪ R,C,card_pos.mp (by rwa [both]),?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact (adj _ _).mp (hf x)
    exact sub h
  · intro u hu v hv ct
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      unfold touch at ct
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (p x ∩ p y).card)
      exact congrArg p (unique x y z (mem_inter.mp hz).1 (mem_inter.mp hz).2)
    · exact False.elim (apart _ hu _ hv ct)
    · exact False.elim (apart _ hv _ hu (by unfold touch at *; rwa [inter_comm]))
    · exact prior _ hu _ hv ct
  · intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    simp
  · rw [both,show 2 - 1 = (1:ℕ) by decide,Nat.mul_one]
    exact card_image_le.trans hb
  · intro t ht notM ct
    have no := notM.resolve_left (by decide)
    obtain ⟨u,hu,ct⟩ := ct
    suffices ∃ w ∈ B, w ∈ t by
      obtain ⟨w,hw,wt⟩ := this
      exact ⟨_,mem_image_of_mem _ hw,singleton_subset_iff.mpr wt⟩
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      unfold touch at ct
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (t ∩ p x).card)
      obtain ⟨zt,zx⟩ := mem_inter.mp hz
      simp only [p,mem_insert,mem_singleton] at zx
      rcases pay t ht x (by rcases zx with rfl|rfl;exact Or.inl zt;exact Or.inr zt) with eq|hit
      · exact False.elim (no (mem_union_left _ (eq ▸ inM x)))
      exact hit
    exact paid t ht (fun h => no (mem_union_right _ h)) _ hu ct

private theorem matched (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    (hi : I.Nonempty) (ind : Independent N I)
    (f : I → α) (inj : Function.Injective f) (hf : ∀ x : I, f x ∈ N x)
    (B : Finset α) (hb : B.card ≤ I.card)
    (pay : ∀ t ∈ G, ∀ x : I, (x.val ∈ t ∨ f x ∈ t) →
      t = {x.val, f x} ∨ ∃ y ∈ B, y ∈ t) :
    Reduction false 2 G := by
  exact merged (R := ∅) adj (empty_subset _) (by simp [pack]) (by simpa using card_pos.mpr hi)
    ind f inj hf (by simp) B (by simpa using hb) (by simp) pay

/-- An irreducible graph has strict expansion on each active independent set. -/
theorem strictExpansion (size : ∀ e ∈ G, e.card = 2)
    (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    (irr : ¬ Reduction false 2 G)
    (hi : I.Nonempty) (ind : Independent N I)
    (active : ∀ x ∈ I, (N x).Nonempty) :
    I.card < (I.biUnion N).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_contra ng
    have small (S : Finset α) (hs : S ⊆ I) (ne : S.Nonempty) (lt : S ≠ I) :
        S.card < (S.biUnion N).card :=
      ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hs,lt⟩) ne
        (fun x hx y hy k => ind x (hs hx) y hy (hs k)) (fun x hx => active x (hs hx))
    have full : I.card ≤ (I.biUnion N).card := by
      obtain ⟨x,hx⟩ := hi
      have count := card_erase_add_one hx
      by_cases he : (I.erase x).Nonempty
      · have bl := small _ (erase_subset _ _) he (fun eq => notMem_erase x I (by rw [eq]; exact hx))
        have mono : (I.erase x).biUnion N ⊆ I.biUnion N := by
          intro y hy
          obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
          exact mem_biUnion.mpr ⟨z,(mem_erase.mp hz).2,hy⟩
        have := card_le_card mono
        omega
      obtain ⟨y,hy⟩ := active x hx
      have hn := card_pos.mpr (show (I.biUnion N).Nonempty from
        ⟨y,mem_biUnion.mpr ⟨x,hx,hy⟩⟩)
      have := mt card_pos.mp he
      omega
    obtain ⟨f,inj,hf⟩ := hallOn I N (by
      intro S hs
      by_cases he : S.Nonempty
      · by_cases eq : S = I
        · exact eq ▸ full
        exact (small S hs he eq).le
      have := mt card_pos.mp he
      omega)
    apply irr
    refine matched adj hi ind f inj hf (I.biUnion N) (by omega) ?_
    intro t ht x h
    right
    rcases h with h | h
    · obtain ⟨y,hy,he⟩ := incident size adj ht h
      exact ⟨y,mem_biUnion.mpr ⟨_,x.property,hy⟩, by simp [he]⟩
    exact ⟨f x,mem_biUnion.mpr ⟨_,x.property,hf x⟩,h⟩

/-- Stronger local version of the tight-set test. If y has only one
neighbour in I, some other neighbour must lie outside I ∪ N(I). -/
theorem tightEscape (size : ∀ e ∈ G, e.card = 2)
    (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    (irr : ¬ Reduction false 2 G)
    (ind : Independent N I) (active : ∀ x ∈ I, (N x).Nonempty)
    (tight : (I.biUnion N).card = I.card + 1)
    {x y : α} (xi : x ∈ I) (edge : y ∈ N x)
    (only : ∀ z ∈ I, y ∈ N z → z = x) :
    ∃ z ∈ N y, z ∉ I ∧ z ∉ I.biUnion N := by
  by_contra ng
  let A := fun u => if u = x then ({y} : Finset α) else N u
  obtain ⟨f,inj,hf⟩ := hallOn I A (by
    intro S hs
    have expand (T : Finset α) (ht : T ⊆ S) (ne : T.Nonempty) (avoid : x ∉ T) :
        T.card < (S.biUnion A).card := by
      have sub := ht.trans hs
      have le : T.biUnion N ⊆ S.biUnion A := by
        intro a ha
        obtain ⟨b,hb,ab⟩ := mem_biUnion.mp ha
        have bx : b ≠ x := fun he => avoid (he ▸ hb)
        exact mem_biUnion.mpr ⟨b,ht hb,by simpa [A,bx] using ab⟩
      exact lt_of_lt_of_le (strictExpansion size adj irr ne
        (fun u hu v hv i => ind u (sub hu) v hv (sub i)) (fun u hu => active u (sub hu)))
        (card_le_card le)
    by_cases h : x ∈ S
    · have hcard := card_erase_add_one h
      by_cases he : (S.erase x).Nonempty
      · have := expand _ (erase_subset _ _) he (notMem_erase x S)
        omega
      have := mt card_pos.mp he
      have pos := card_pos.mpr (show (S.biUnion A).Nonempty from
        ⟨y,mem_biUnion.mpr ⟨x,h,by simp [A]⟩⟩)
      omega
    by_cases he : S.Nonempty
    · exact (expand _ Subset.rfl he h).le
    have := mt card_pos.mp he
    omega)
  have forced (u : I) (ux : u.val = x) : f u = y := by simpa [A,ux] using hf u
  have free (u : I) : f u ∈ N u.val := by
    by_cases h : u.val = x
    · rwa [forced u h,h]
    simpa [A,h] using hf u
  have covered (z : α) (hz : z ∈ N y) (zx : z ≠ x) : z ∈ I.biUnion N := by
    by_contra h
    exact ng ⟨z,hz,fun hi => zx (only z hi ((adj z y).mpr
      (by rw [pair_comm];exact (adj y z).mp hz))),h⟩
  have count := card_erase_add_one (mem_biUnion.mpr ⟨x,xi,edge⟩ : y ∈ I.biUnion N)
  apply irr
  refine matched adj ⟨x,xi⟩ ind f inj free ((I.biUnion N).erase y) (by omega) ?_
  intro t ht u hu
  rcases hu with hu | hu
  · obtain ⟨z,hz,he⟩ := incident size adj ht hu
    by_cases eq : z = y
    · left
      rw [he,eq,forced u (only _ u.property (eq ▸ hz))]
    right
    exact ⟨z,mem_erase.mpr ⟨eq,mem_biUnion.mpr ⟨_,u.property,hz⟩⟩,by simp [he]⟩
  by_cases eq : f u = y
  · obtain ⟨z,hz,he⟩ := incident size adj ht (eq ▸ hu : y ∈ t)
    by_cases zx : z = x
    · left
      rw [he,zx,only _ u.property (eq ▸ free u), eq, pair_comm]
    have zy : z ≠ y := by
      intro h
      have := size t ht
      simp [he,h] at this
    exact Or.inr ⟨z,mem_erase.mpr ⟨zy,covered _ hz zx⟩,by simp [he]⟩
  exact Or.inr ⟨_,mem_erase.mpr ⟨eq,mem_biUnion.mpr ⟨_,u.property,free u⟩⟩,hu⟩

/-- In particular, if I has one fewer vertex than its complement, every
vertex outside I sees at least two members. -/
theorem tightTwo (size : ∀ e ∈ G, e.card = 2)
    (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    (irr : ¬ Reduction false 2 G) (hi : I.Nonempty)
    (ind : Independent N I) (active : ∀ x ∈ I, (N x).Nonempty)
    (B : Finset α) (sub : I.biUnion N ⊆ B)
    (tight : B.card = I.card + 1)
    {y : α} (yb : y ∈ B) (around : N y ⊆ I ∪ B) :
    ∃ x ∈ I, ∃ z ∈ I, x ≠ z ∧ y ∈ N x ∧ y ∈ N z := by
  have h := strictExpansion size adj irr hi ind active
  have he := eq_of_subset_of_card_le sub (by omega)
  subst B
  obtain ⟨x,hx,edge⟩ := mem_biUnion.mp yb
  by_contra ng
  obtain ⟨z,hz,ni,nb⟩ := tightEscape size adj irr ind active tight hx edge (by
    intro z hi hy
    by_contra ne
    exact ng ⟨x,hx,z,hi,Ne.symm ne,edge,hy⟩)
  exact nb ((mem_union.mp (around hz)).resolve_left ni)

/-- A matching outside the closed neighbourhood of I may use all payments
on N(I) for free. Simultaneous savings of disjoint components add. -/
theorem fenced (size : ∀ e ∈ G, e.card = 2)
    (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    (irr : ¬ Reduction false 2 G)
    (ind : Independent N I) (active : ∀ x ∈ I, (N x).Nonempty)
    {R : Finset (Row α)} (sub : R ⊆ G) (prior : pack 2 R)
    (hi : 0 < I.card + R.card)
    (sep : ∀ t ∈ R, ∀ z ∈ t, z ∉ I ∪ I.biUnion N)
    (B : Finset α)
    (paid : ∀ t ∈ G, t ∉ R → ∀ e ∈ R, touch 2 t e → ∃ z ∈ B, z ∈ t) :
    I.card + R.card < ((I.biUnion N) ∪ B).card := by
  obtain ⟨f,inj,hf⟩ := hallOn I N (by
    intro S hs
    by_cases ne : S.Nonempty
    · exact (strictExpansion size adj irr ne
        (fun u hu v hv i => ind u (hs hu) v hv (hs i)) (fun u hu => active u (hs hu))).le
    have := mt card_pos.mp ne
    omega)
  by_contra ng
  apply irr
  refine merged adj sub prior hi ind f inj hf ?_ _ (le_of_not_gt ng) ?_ ?_
  · intro t ht x
    exact ⟨fun h => sep _ ht _ h (mem_union_left _ x.property), fun h =>
      sep _ ht _ h (mem_union_right _ (mem_biUnion.mpr ⟨_,x.property,hf x⟩))⟩
  · intro t ht nr e he ct
    obtain ⟨z,hz,zt⟩ := paid t ht nr e he ct
    exact ⟨z,mem_union_right _ hz,zt⟩
  · intro t ht x h
    right
    rcases h with h | h
    · obtain ⟨y,hy,he⟩ := incident size adj ht h
      exact ⟨y,mem_union_left _ (mem_biUnion.mpr ⟨_,x.property,hy⟩),by simp [he]⟩
    exact ⟨_,mem_union_left _ (mem_biUnion.mpr ⟨_,x.property,hf x⟩),h⟩

/-- The deletion inequality from explicit matching and independence data.
Here L counts unmatched edges that touch R after deleting Z. In a union of
b trees perfectly matched by R there are exactly |R| − b such edges. -/
theorem deletionBound (size : ∀ e ∈ G, e.card = 2)
    (adj : ∀ x y, y ∈ N x ↔ ({x,y} : Row α) ∈ G)
    (irr : ¬ Reduction false 2 G)
    (ind : Independent N I) (active : ∀ x ∈ I, (N x).Nonempty)
    {R L : Finset (Row α)} (sub : R ⊆ G) (prior : pack 2 R)
    (sep : ∀ t ∈ R, ∀ z ∈ t, z ∉ I ∪ I.biUnion N)
    (Z : Finset α) (hz : Z.Nonempty) (legal : L ⊆ G)
    (rest : ∀ t ∈ G, t ∉ R → ∀ e ∈ R, touch 2 t e → (∃ z ∈ Z, z ∈ t) ∨ t ∈ L)
    {b c : ℕ} (a : L.card + b ≤ R.card)
    (d : ((I.biUnion N) \ Z).card + c ≤ I.card) :
    b + c < Z.card := by
  by_cases pos : 0 < I.card + R.card
  · have existsPoint (t : L) : ∃ z, z ∈ t.val := card_pos.mp (by rw [size _ (legal t.property)];decide)
    choose point hp using existsPoint
    let B := L.attach.image point
    have low := fenced size adj irr ind active sub prior pos sep (Z ∪ B) (by
      intro t ht nr e he ct
      rcases rest t ht nr e he ct with h|h
      · obtain ⟨z,hz,zt⟩ := h
        exact ⟨z,mem_union_left _ hz,zt⟩
      exact ⟨_,mem_union_right _ (mem_image_of_mem point (mem_attach L ⟨t,h⟩)),hp ⟨t,h⟩⟩)
    have ub : B.card ≤ L.card := card_image_le.trans (le_of_eq card_attach)
    have mono : (I.biUnion N) ∪ (Z ∪ B) ⊆ ((I.biUnion N) \ Z) ∪ (Z ∪ B) := by
      intro z h
      rcases mem_union.mp h with h | h
      · by_cases zl : z ∈ Z
        · exact mem_union_right _ (mem_union_left _ zl)
        exact mem_union_left _ (mem_sdiff.mpr ⟨h,zl⟩)
      exact mem_union_right _ h
    have upper := (card_le_card mono).trans (card_union_le _ _)
    have := card_union_le Z B
    omega
  have := card_pos.mpr hz
  omega

theorem pairExpansion {F : Finset (Row α)} (x y : α)
    (size : ∀ t ∈ F, t.card = 4) (no : ¬ Reduction true 4 F)
    (adj : ∀ a b, b ∈ N a ↔ ({a,b} : Row α) ∈ link y (link x F))
    (hi : I.Nonempty) (ind : Independent N I) (active : ∀ a ∈ I, (N a).Nonempty) :
    I.card < (I.biUnion N).card :=
  strictExpansion (sizeLink (sizeLink size)) adj (fun r => no (pairLink x y size r))
    hi ind active

end LinkReduction

/-! No external adjacency matrix or assumptions on slot lists are needed. -/
namespace LinkReduction
open Finset
variable {α : Type*} [DecidableEq α] {T G : Finset (Row α)} {X : Finset α}

def points (G : Finset (Row α)) : Finset α := G.biUnion id
def nbr (G : Finset (Row α)) (a : α) := points (link a G)

theorem adjacent (size : ∀ e ∈ G, e.card = 2) (u v : α) :
    v ∈ nbr G u ↔ ({u,v} : Row α) ∈ G := by
  constructor
  · intro h
    obtain ⟨t,ht,vt⟩ := mem_biUnion.mp h
    obtain ⟨y,rfl⟩ := card_eq_one.mp (sizeLink size t ht)
    have h' := mem_singleton.mp vt
    subst y
    exact (inLink ht).2
  intro h
  have ne : v ≠ u := by
    intro he
    have := size _ h
    simp [he] at this
  have hl : ({v} : Row α) ∈ link u G := by
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,
      erase_insert (by simpa using Ne.symm ne)⟩
  exact mem_biUnion.mpr ⟨_,hl,mem_singleton_self v⟩

theorem activeNbr (size : ∀ e ∈ G, e.card = 2)
    {x : α} (hx : x ∈ points G) : (nbr G x).Nonempty := by
  obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
  have hl : t.erase x ∈ link x G := mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hx⟩,rfl⟩
  obtain ⟨w,hw⟩ := card_pos.mp (by rw [sizeLink size _ hl];decide : 0 < (t.erase x).card)
  exact ⟨w,mem_biUnion.mpr ⟨_,hl,hw⟩⟩

theorem starLists (size : ∀ t ∈ T, t.card = 3) (no : ¬ Reduction false 3 T)
    (meets : ∀ t ∈ T, ∃ i ∈ X, i ∈ t) {z : α} (ext : z ∉ X) :
    let G := link z T
    let B := points G ∩ X
    let S := points G \ X
    (∀ J ⊆ S, J.Nonempty → J.card < (J.biUnion (nbr G)).card) ∧
    (S.Nonempty → S.card < B.card) ∧
    (S.Nonempty → B.card = S.card + 1 → ∀ i ∈ B,
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ({z,u,i} : Row α) ∈ T ∧ ({z,v,i} : Row α) ∈ T) := by
  intro G B S
  have rank : ∀ e ∈ G, e.card = 2 := sizeLink size
  have noG : ¬ Reduction false 2 G :=
    fun r => no (weaken (lift z (by decide : 1 ≤ 2) size r))
  have valid (x) (hx : x ∈ S) (y) (hy : y ∈ nbr G x) : y ∈ B := by
    have e := (adjacent rank x y).mp hy
    refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,e,by simp⟩,?_⟩
    obtain ⟨i,hi,he⟩ := meets _ (inLink e).2
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact False.elim (ext hi)
    · exact False.elim ((mem_sdiff.mp hx).2 hi)
    exact hi
  have ind : Independent (nbr G) S :=
    fun x hx y hy k => (mem_sdiff.mp k).2 (mem_inter.mp (valid _ hx _ hy)).2
  have active (u) (hu : u ∈ S) := activeNbr rank (mem_sdiff.mp hu).1
  have le : S.biUnion (nbr G) ⊆ B := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    exact valid _ hx _ hy
  refine ⟨?_,fun ne => lt_of_lt_of_le (strictExpansion rank (adjacent rank) noG
    ne ind active) (card_le_card le),?_⟩
  · intro J hs hj
    exact strictExpansion rank (adjacent rank) noG hj
      (fun x hx y hy k => ind _ (hs hx) _ hy (hs k)) (fun x hx => active _ (hs hx))
  intro hs h i hi
  have around : nbr G i ⊆ S ∪ B := by
    intro y hy
    have a : y ∈ points G :=
      mem_biUnion.mpr ⟨_,(adjacent rank _ _).mp hy,by simp⟩
    by_cases h : y ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨a,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,h⟩)
  obtain ⟨u,hu,v,hv,uv,p,q⟩ := tightTwo rank (adjacent rank) noG hs ind active B le h hi around
  exact ⟨u,hu,v,hv,uv,(inLink ((adjacent rank _ _).mp p)).2,
    (inLink ((adjacent rank _ _).mp q)).2⟩

end LinkReduction

/-! Deleting paid faces preserves fullness. This starts the graph
inequalities from the minimal counterexample in disjoint tetrahedra §2. -/
namespace LinkReduction
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Row α)}

def Full (F : Finset (Row α)) : Prop :=
  ∀ t : Row α, t.card = 4 → (∀ g ⊆ t, g.card = 3 → ∃ v ∈ F, g ⊆ v) → t ∈ F

def NoThree (F : Finset (Row α)) : Prop :=
  ∀ R ⊆ F, pack 2 R → R.card ≤ 2

def Bound (F : Finset (Row α)) : Prop :=
  ∃ M C : Finset (Row α), M ⊆ F ∧ pack 4 M ∧ (∀ g ∈ C, g.card = 3) ∧
    C.card ≤ M.card * 3 ∧ ∀ u ∈ F, hits C u

structure Minimal (F : Finset (Row α)) : Prop where
  size : ∀ t ∈ F, t.card = 4
  full : Full F
  few : NoThree F
  fails : ¬ Bound F
  smaller : ∀ H ⊆ F, H.card < F.card → Full H → NoThree H → Bound H

theorem Minimal.noClosed (h : Minimal F) : ¬ Reduction true 4 F := by
  classical
  rintro ⟨M,C,non,sub,pk,faces,cost,cov⟩
  let H := F.filter (fun t => ¬ hits C t)
  have old : H ⊆ F := filter_subset _ _
  have full : Full H := by
    intro t ht hs
    refine mem_filter.mpr ⟨h.full t ht ?_,?_⟩
    · intro g gs gc
      obtain ⟨v,hv,gv⟩ := hs _ gs gc
      exact ⟨v,old hv,gv⟩
    rintro ⟨g,hg,gs⟩
    obtain ⟨v,hv,gv⟩ := hs _ gs (by have := faces _ hg;omega)
    exact (mem_filter.mp hv).2 ⟨g,hg,gv⟩
  have far (u) (hu : u ∈ H) (t) (ht : t ∈ M) (ct : touch 4 u t) : False :=
    (mem_filter.mp hu).2 (cov _ (old hu) (Or.inl rfl) ⟨_,ht,ct⟩)
  have sep (t) (ht : t ∈ M) : t ∉ H := fun nh => far _ nh _ ht
    (by unfold touch;rw [inter_self,h.size _ (sub ht)];decide)
  have lt : H.card < F.card := by
    obtain ⟨t,ht⟩ := non
    exact card_lt_card ⟨old,fun rev => sep t ht (rev (sub ht))⟩
  obtain ⟨R,D,rs,rp,df,dc,dh⟩ := h.smaller H old lt full
    (fun U us up => h.few U (us.trans old) up)
  apply h.fails
  refine ⟨M ∪ R,C ∪ D,union_subset sub (rs.trans old),?_,?_,?_,?_⟩
  · intro u hu t ht ct
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp ht with ht|ht
    · exact pk u hu t ht ct
    · exact False.elim (far _ (rs ht) _ hu (by unfold touch at *; rwa [inter_comm]))
    · exact False.elim (far _ (rs hu) _ ht ct)
    exact rp u hu t ht ct
  · intro g hg
    rcases mem_union.mp hg with hg|hg
    · have := faces _ hg
      omega
    exact df g hg
  · have dis : Disjoint M R := disjoint_left.mpr (fun _ hm hr => sep _ hm (rs hr))
    rw [card_union_of_disjoint dis]
    have := card_union_le C D
    omega
  · intro t ht
    by_cases hc : hits C t
    · obtain ⟨g,hg,gt⟩ := hc
      exact ⟨g,mem_union_left _ hg,gt⟩
    obtain ⟨g,hg,gt⟩ := dh t (mem_filter.mpr ⟨ht,hc⟩)
    exact ⟨g,mem_union_right _ hg,gt⟩

theorem Minimal.strict (h : Minimal F) (x y : α) {I : Finset α}
    (hi : I.Nonempty) (sub : I ⊆ points (link y (link x F)))
    (ind : Independent (nbr (link y (link x F))) I) :
    I.card < (I.biUnion (nbr (link y (link x F)))).card := by
  have size := @sizeLink α _ (link x F) 2 y (sizeLink h.size)
  exact pairExpansion x y h.size h.noClosed (adjacent size) hi ind
    (fun _ hx => activeNbr size (sub hx))

end LinkReduction
