import CriticalFK.P1987Tracks

/-! P1987: THE TREE OF THE CALLERS. If the numbers of the blueprints B'_i behave like those of the legal blueprints B_i, then for large i the B'_i can
be finished to legal ones: parents first, the boundary of every caller behaves like the one in x_i, its target is found at the like place, its walk
is legal, and its children are born alike. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)
open P1302 (callers readsTarget)

/-- The place of the target of a caller with the boundary V. -/
def aimAt (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (B : Blueprint) (a : S12.Address) (V : List ℕ) : ℕ :=
  V.idxOf (((B.sheet (β a)).list[ι a]?.getD 0) + 1)

/-- The boundary of a caller, read off the blueprint, n the length of its address. -/
def viewF (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (B : Blueprint) : ℕ → S12.Address → List ℕ
  | 0, _ => rimView B.runs.length (B.sheet []).source
  | n+1, a => if a = [0] then rimView B.runs.sum (B.sheet [0]).source else
      match ((B.sheet a.dropLast).steps.map Prod.fst)[B.born a]? with
      | some (.face _ r) => rimView r.sum (B.sheet a).source
      | some (.bridge s j) => if β a = a then rimView j (B.sheet a).source else
          cutView (runF (frameAt (viewF β ι B n a.dropLast) (B.sheet a.dropLast).source (aimAt β ι B a.dropLast (viewF β ι B n a.dropLast)))
            (((B.sheet a.dropLast).steps.map Prod.fst).take (B.born a))) s j
      | none => []

def view' (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (B : Blueprint) (a : S12.Address) : List ℕ := viewF β ι B a.length a
def aim' (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (B : Blueprint) (a : S12.Address) : ℕ := aimAt β ι B a (view' β ι B a)

variable {c : FiniteChartCode} {E : S12.Address → Prop} {β : S12.Address → S12.Address} {ι : S12.Address → ℕ} {T : S12.Address → Set Pair}
  {B B' : ℕ → Blueprint} {W : ℕ → Views}

theorem view_child {B : Blueprint} {a : S12.Address} (h1 : a ≠ []) (h2 : a ≠ [0]) : view' β ι B a =
    match ((B.sheet a.dropLast).steps.map Prod.fst)[B.born a]? with
      | some (.face _ r) => rimView r.sum (B.sheet a).source
      | some (.bridge s j) => if β a = a then rimView j (B.sheet a).source else cutView (frameOf B (view' β ι B) (aim' β ι B) a.dropLast (B.born a)) s j
      | none => [] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => h1 (List.length_eq_zero_iff.1 h))
  have hd : a.dropLast.length = n := by simp [hn]
  rw [view', hn]
  simp only [viewF, ite_eq_right h2]
  rw [frameOf, aim', view', hd]

theorem reads_mem {a : S12.Address} (h : readsTarget c a) : a ∈ callers c := by
  obtain ⟨q, hq, rfl, -⟩ := h
  refine P1596.mem_callers.2 ⟨q, hq, List.mem_filter.2 ⟨(List.mem_inits _ _).2 List.prefix_rfl, ?_⟩⟩
  cases q.address <;> simp

/-- What the induction gives for the caller a. -/
structure Good (c : FiniteChartCode) (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (T : S12.Address → Set Pair) (B B' : ℕ → Blueprint)
    (W : ℕ → Views) (a : S12.Address) : Prop where
  len : Tied (T (β a)) (fun i => ((W i).view a).length) fun i => (view' β ι (B' i) a).length
  view : readsTarget c a ∨ β a ≠ a → Alike (T (β a)) (fun i => (W i).view a) fun i => view' β ι (B' i) a

/-- What it gives for a reader. -/
structure Walks (c : FiniteChartCode) (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (T : S12.Address → Set Pair) (B B' : ℕ → Blueprint)
    (W : ℕ → Views) (a : S12.Address) (L : List Strip) : Prop where
  place : ∀ᶠ i in atTop, ((B' i).sheet a).source < (view' β ι (B' i) a).length
  aim : ∀ᶠ i in atTop, aim' β ι (B' i) a ≠ ((B' i).sheet a).source ∧ ∃ v, ((B' i).sheet (β a)).list[ι a]? = some v ∧
    (view' β ι (B' i) a)[aim' β ι (B' i) a]? = some (v + 1)
  legal : ∀ᶠ i in atTop, ∀ (t : ℕ) (e : F14.Step), (right L i)[t]? = some e →
    (lengthStep (runF (frameAt (view' β ι (B' i) a) ((B' i).sheet a).source (aim' β ι (B' i) a)) ((right L i).take t)).lengths e).isSome
  frames : ∀ n ≤ L.length, Frames (T (β a)) (fun i => runF ((W i).frame a 0) (left (L.take n) i))
    fun i => runF (frameAt (view' β ι (B' i) a) ((B' i).sheet a).source (aim' β ι (B' i) a)) (right (L.take n) i)

theorem tie_lt {T : Set Pair} (D : Duo T) {f f' g g' : ℕ → ℕ} (hf : Tied T f f') (hg : Tied T g g') (h : ∃ᶠ i in atTop, f i < g i) :
    ∀ᶠ i in atTop, f i < g i ∧ f' i < g' i :=
  (D.le_of (D.shift hf 1) hg (h.mono fun i hi => by omega)).mono fun i hi => by omega

theorem tie_ne {T : Set Pair} (D : Duo T) {f f' g g' : ℕ → ℕ} (hf : Tied T f f') (hg : Tied T g g') (h : ∀ᶠ i in atTop, f i ≠ g i) :
    ∀ᶠ i in atTop, f' i ≠ g' i := by
  rcases D.order hf hg with h1 | h1
  · rcases D.order hg hf with h2 | h2
    · obtain ⟨i, a1, a2, a3⟩ := (h1.and (h2.and h)).exists
      omega
    · exact h2.mono fun i hi => by omega
  · exact h1.mono fun i hi => by omega

theorem tie_eq {T : Set Pair} (D : Duo T) {f f' g g' : ℕ → ℕ} (hf : Tied T f f') (hg : Tied T g g') (h : ∃ᶠ i in atTop, f i = g i) :
    ∀ᶠ i in atTop, f' i = g' i := by
  filter_upwards [D.le_of hf hg (h.mono fun i hi => by omega), D.le_of hg hf (h.mono fun i hi => by omega)] with i h1 h2
  omega

variable (H : Tracks c E β ι T B B') (hW : ∀ i, Known c β ι (B i) (W i))
include H hW

/-- **A reader walks alike.** -/
theorem walks_of {a : S12.Address} (hr : readsTarget c a) (hg : Good c β ι T B B' W a)
    {L : List Strip} (hL : ∀ p ∈ L, Words (T (β a)) p.1 p.2)
    (hs : ∀ᶠ i in atTop, ((B i).sheet a).steps.map Prod.fst = left L i ∧ ((B' i).sheet a).steps.map Prod.fst = right L i) :
    Walks c β ι T B B' W a L := by
  have ha := reads_mem hr
  have D := H.duo (β a)
  have hV := hg.view (.inl hr)
  have F := fun i => flow_of (hW i).legal
  obtain ⟨v, v', hv, hl⟩ := H.entry a ha hr
  have hsrc := H.source a ha hr
  have hplace := tie_lt D hsrc hg.len (.of_forall fun i => (F i).place a ha)
  -- the target in x_i
  have hx : ∀ᶠ i in atTop, ((W i).view a)[(W i).target a]? = some (v i + 1) := by
    filter_upwards [hl] with i hi
    obtain ⟨w, h1, h2, -⟩ := (hW i).aims a ha hr
    rw [hi.1, Option.some.injEq] at h1
    rw [h1]; exact h2
  have hm := hV.both_mem D hv (hx.mono fun i hi => List.mem_of_getElem? hi).frequently
  obtain ⟨r, r', hrr, hr1, hr2⟩ : ∃ r r' : ℕ → ℕ, Tied (T (β a)) r r' ∧ (∀ i, r i = ((W i).view a).idxOf (v i + 1)) ∧
      ∀ i, r' i = (view' β ι (B' i) a).idxOf (v' i + 1) := ⟨_, _, hV.idx D hv, fun _ => rfl, fun _ => rfl⟩
  have hf : ∀ᶠ i in atTop, ((W i).view a)[r i]? = some (v i + 1) ∧ (view' β ι (B' i) a)[r' i]? = some (v' i + 1) :=
    hm.mono fun i hi => ⟨by rw [hr1]; exact idx_get hi.1, by rw [hr2]; exact idx_get hi.2⟩
  have htx : ∀ᶠ i in atTop, (W i).target a = r i := by
    filter_upwards [hx, hf] with i h1 h2
    exact nz_place ((F i).nodup' ha) h1 h2.1 (Nat.succ_ne_zero _)
  have hty : ∀ᶠ i in atTop, aim' β ι (B' i) a = r' i := by
    filter_upwards [hl] with i h1
    rw [aim', aimAt, h1.2, hr2]; rfl
  have hne := tie_ne D hrr hsrc (htx.mono fun i hi => hi ▸ ((hW i).legal.aim a ha (.inr (.inl hr))).1)
  have hrl : ∀ᶠ i in atTop, r i < ((W i).view a).length ∧ r' i < (view' β ι (B' i) a).length := hf.mono fun i hi =>
    ⟨(List.getElem?_eq_some_iff.1 hi.1).1, (List.getElem?_eq_some_iff.1 hi.2).1⟩
  have hF : Frames (T (β a)) (fun i => (W i).frame a 0) fun i => frameAt (view' β ι (B' i) a) ((B' i).sheet a).source (aim' β ι (B' i) a) := by
    have h1 := frame_alike D hV hsrc hrr ((hplace.and hrl).mono fun i hi => ⟨⟨hi.1.1, hi.2.1⟩, hi.1.2, hi.2.2⟩)
    refine fun s => (h1 s).congr (htx.mono fun i hi => ?_) (hty.mono fun i hi => ?_)
    · simp only; rw [(F i).start a ha, hi]
    · simp only; rw [hi]
  have hwalk := walk D L hL hF (hs.mono fun i hi t e he => by
    have := (F i).legal_steps ha t e (by rw [hi.1]; exact he)
    rwa [hi.1] at this)
  refine ⟨hplace.mono fun i hi => hi.2, ?_, hwalk.1, hwalk.2⟩
  filter_upwards [hl, hf, hty, hne] with i h1 h2 h3 h4
  exact ⟨h3 ▸ h4, v' i, h1.2, h3 ▸ h2.2⟩

/-- **The children are born alike.** -/
theorem good_child {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {L : List Strip} (hw : Walks c β ι T B B' W b.dropLast L)
    (hs : ∀ᶠ i in atTop, ((B i).sheet b.dropLast).steps.map Prod.fst = left L i ∧ ((B' i).sheet b.dropLast).steps.map Prod.fst = right L i)
    {n : ℕ} (hn : Leaves T β L n b) (hbo : ∀ᶠ i in atTop, (B i).born b = (left (L.take n) i).length ∧ (B' i).born b = (right (L.take n) i).length) :
    Good c β ι T B B' W b ∧ ∀ᶠ i in atTop, ∃ e : F14.Step, (((B' i).sheet b.dropLast).steps.map Prod.fst)[(B' i).born b]? = some e ∧
      match e with
      | .face _ runs => view' β ι (B' i) b = rimView runs.sum ((B' i).sheet b).source ∧ β b = b
      | .bridge s j => if ∃ v ∈ cutView (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) b.dropLast ((B' i).born b)) s j, v ≠ 0
          then view' β ι (B' i) b = cutView (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) b.dropLast ((B' i).born b)) s j ∧ β b = β b.dropLast
          else view' β ι (B' i) b = rimView j ((B' i).sheet b).source ∧ β b = b := by
  have F := fun i => flow_of (hW i).legal
  have hd := P1596.drop_mem hb h1 h2
  have D := H.duo (β b)
  -- the source of b, if it matters
  have hsrc : β b = b → ∀ {p p' : ℕ → ℕ}, Tied (T b) p p' → (∀ᶠ i in atTop, (W i).view b = rimView (p i) ((B i).sheet b).source ∧
      view' β ι (B' i) b = rimView (p' i) ((B' i).sheet b).source) → Good c β ι T B B' W b := by
    intro he p p' hp hv
    have hlen : ∀ p i, (rimView p i).length = p := fun p i => by simp [rimView]
    refine ⟨?_, fun hr => ?_⟩
    · rw [he]
      exact (H.duo b).congr _ hp _ (hv.mono fun i hi => by simp only; rw [hi.1, hlen]) (hv.mono fun i hi => by simp only; rw [hi.2, hlen])
    · have hr := hr.resolve_right fun h => h he
      have h3 := H.source b hb hr
      have h4 := tie_lt D h3 (he.symm ▸ hp) (hv.mono fun i hi => by
        have := (F i).place b hb
        rwa [hi.1, hlen] at this).frequently
      exact (rim_alike D (he.symm ▸ hp) h3 h4).congr (hv.mono fun i hi => hi.1.symm) (hv.mono fun i hi => hi.2.symm)
  -- the steps at which b is born
  have hstep : ∀ {p : Strip} {e e' : ℕ → F14.Step}, L[n]? = some p → (∀ i, p.1 i = [e i]) → (∀ i, p.2 i = [e' i]) → ∀ᶠ i in atTop,
      (((B i).sheet b.dropLast).steps.map Prod.fst)[(B i).born b]? = some (e i) ∧ (((B' i).sheet b.dropLast).steps.map Prod.fst)[(B' i).born b]? = some (e' i) := by
    intro p e e' hp h3 h4
    filter_upwards [hs, hbo] with i h5 h6
    rw [h5.1, h5.2, h6.1, h6.2]
    exact ⟨left_get hp i (h3 i), right_get hp i (h4 i)⟩
  have hkid : ∀ i, ∃ e : F14.Step, (((B i).sheet b.dropLast).steps.map Prod.fst)[(B i).born b]? = some e ∧
      match e with
      | .face _ runs => (W i).view b = rimView runs.sum ((B i).sheet b).source ∧ (W i).birth b = b
      | .bridge s j => if ∃ v ∈ cutView ((W i).frame b.dropLast ((B i).born b)) s j, v ≠ 0
          then (W i).view b = cutView ((W i).frame b.dropLast ((B i).born b)) s j ∧ (W i).birth b = (W i).birth b.dropLast
          else (W i).view b = rimView j ((B i).sheet b).source ∧ (W i).birth b = b := fun i => by
    obtain ⟨e, he, h⟩ := (F i).kids b hb h1 h2
    exact ⟨e.1, by rw [List.getElem?_map, he]; rfl, h⟩
  have hbirth := fun i => (hW i).birth b hb
  have hbirth' := fun i => (hW i).birth b.dropLast hd
  have hpne : β b.dropLast ≠ b := fun h => by
    have := ((F 0).birth_prefix _ _ rfl hd).1.length_le
    rw [hbirth' 0, h] at this
    have := List.length_pos_iff.2 h1
    simp at *; omega
  rcases hn with ⟨s, j, j', hp, hj, hj'⟩ | ⟨s, r, r', hp, he, hr⟩
  · -- a bridge
    have hst := hstep (e := fun i => .bridge s (j i)) (e' := fun i => .bridge s (j' i)) hp (fun _ => rfl) fun _ => rfl
    have hnL : n ≤ L.length := (List.getElem?_eq_some_iff.1 hp).1.le
    have hfr := hw.frames n hnL
    have hcut := cut_alike (H.duo (β b.dropLast)) hfr s hj
    have ex : ∀ᶠ i in atTop, runF ((W i).frame b.dropLast 0) (left (L.take n) i) = (W i).frame b.dropLast ((B i).born b) := by
      filter_upwards [hs, hbo, hst] with i h3 h4 h5
      have hlt : (B i).born b ≤ ((B i).sheet b.dropLast).steps.length := by
        have := (List.getElem?_eq_some_iff.1 h5.1).1; rw [List.length_map] at this; exact this.le
      rw [(F i).frame_eq hd hlt, h3.1, h4.1, left_cut L n i, List.take_left]
    have ey : ∀ᶠ i in atTop, runF (frameAt (view' β ι (B' i) b.dropLast) ((B' i).sheet b.dropLast).source (aim' β ι (B' i) b.dropLast)) (right (L.take n) i) =
        frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) b.dropLast ((B' i).born b) := by
      filter_upwards [hs, hbo] with i h3 h4
      rw [frameOf, h3.2, h4.2, right_cut L n i, List.take_left]
    have hcut' := hcut.congr (ex.mono fun i hi => by simp only; rw [hi]) (ey.mono fun i hi => by simp only; rw [hi])
    have hvy : ∀ᶠ i in atTop, view' β ι (B' i) b = if β b = b then rimView (j' i) ((B' i).sheet b).source else
        cutView (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) b.dropLast ((B' i).born b)) s (j' i) := by
      filter_upwards [hst] with i h3
      rw [view_child h1 h2, h3.2]
    have hvx : ∀ᶠ i in atTop, if ∃ v ∈ cutView ((W i).frame b.dropLast ((B i).born b)) s (j i), v ≠ 0
          then (W i).view b = cutView ((W i).frame b.dropLast ((B i).born b)) s (j i) ∧ β b = β b.dropLast
          else (W i).view b = rimView (j i) ((B i).sheet b).source ∧ β b = b := by
      filter_upwards [hst] with i h3
      obtain ⟨e, h4, h5⟩ := hkid i
      rw [h3.1, Option.some.injEq] at h4
      subst h4
      simpa only [hbirth, hbirth'] using h5
    rcases hcut'.old (H.duo (β b.dropLast)) with ho | ho
    · -- old labels: the boundary is the piece which is cut off
      have hbb : β b = β b.dropLast := by
        obtain ⟨i, h3, h4⟩ := (hvx.and ho).exists
        rw [ite_eq_left h4.1] at h3; exact h3.2
      have hbn : β b ≠ b := hbb ▸ hpne
      have hA : Alike (T (β b)) (fun i => (W i).view b) fun i => view' β ι (B' i) b := by
        rw [hbb]
        refine hcut'.congr ?_ ?_
        · filter_upwards [hvx, ho] with i h3 h4
          rw [ite_eq_left h4.1] at h3; exact h3.1.symm
        · filter_upwards [hvy] with i h3
          rw [h3, ite_eq_right hbn]
      refine ⟨⟨hA.length D, fun _ => hA⟩, ?_⟩
      filter_upwards [hst, hvy, ho] with i h3 h4 h5
      refine ⟨_, h3.2, ?_⟩
      simp only
      rw [ite_eq_left h5.2]
      exact ⟨by rw [h4, ite_eq_right hbn], hbb⟩
    · have hbb : β b = b := by
        obtain ⟨i, h3, h4⟩ := (hvx.and ho).exists
        rw [ite_eq_right (by push Not; exact h4.1)] at h3; exact h3.2
      refine ⟨hsrc hbb hj' ?_, ?_⟩
      · filter_upwards [hvx, hvy, ho] with i h3 h4 h5
        rw [ite_eq_right (by push Not; exact h5.1)] at h3
        exact ⟨h3.1, by rw [h4, ite_eq_left hbb]⟩
      · filter_upwards [hst, hvy, ho] with i h3 h4 h5
        refine ⟨_, h3.2, ?_⟩
        simp only
        rw [ite_eq_right (by push Not; exact h5.2)]
        exact ⟨by rw [h4, ite_eq_left hbb], hbb⟩
  · -- a ring
    have hst := hstep (e := fun i => .face s (r i)) (e' := fun i => .face s (r' i)) hp (fun _ => rfl) fun _ => rfl
    have hvy : ∀ᶠ i in atTop, view' β ι (B' i) b = rimView (r' i).sum ((B' i).sheet b).source := by
      filter_upwards [hst] with i h3
      rw [view_child h1 h2, h3.2]
    refine ⟨hsrc he hr ?_, ?_⟩
    · filter_upwards [hst, hvy] with i h3 h4
      obtain ⟨e, h5, h6⟩ := hkid i
      rw [h3.1, Option.some.injEq] at h5
      subst h5
      exact ⟨h6.1, h4⟩
    · filter_upwards [hst, hvy] with i h3 h4
      exact ⟨_, h3.2, h4, he⟩

end CriticalFK.P1987
