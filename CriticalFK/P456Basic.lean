import CriticalFK.S42Defs
import CriticalFK.P143OwnJump
import CriticalFK.P143Times

/-! # P456, part 1. The infimum before a time, the time of the minimum, pieces of a path

`E` is the sample space of `S42.bridgeLaw`: `((height, duration), path)`. `pre s x` is the path `x` on `[0,s)` up to the time of its
minimum, measured from the minimum. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (Val BackAt FwdAt NoLink back leftNeBot le_leftLim_of le_value_of)

abbrev SP := S42.SidePath
abbrev E := (ℝ × ℝ) × SP

/-- A dense sequence of times. -/
def dq (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

lemma exists_dq {a b : ℝ≥0} (h : a < b) : ∃ n, dq n ∈ Ioo a b := by
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨n, hn⟩

/-- `inf_{[0,s)} x`; `x 0` for `s = 0`. -/
def mn (s : ℝ≥0) (x : SP) : ℝ := ⨅ n, if dq n < s then x.val (dq n) else x.val 0

/-- The time of the minimum on `[0,s)`. -/
def gm (s : ℝ≥0) (x : SP) : ℝ≥0 := ⨆ n, if dq n < s ∧ mn s x < mn (dq n) x then dq n else 0

lemma cadlag_cut (g : ℝ≥0) (c : ℝ) {f : ℝ≥0 → ℝ} (hf : IsCadlag f) : IsCadlag fun t => if t < g then f t - c else 0 := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rcases lt_or_ge a g with h | h
    · have h1 : Tendsto (fun t => f t - c) (𝓝[>] a) (𝓝 (f a - c)) := (hf.isRightContinuous a).tendsto.sub_const c
      rw [ContinuousWithinAt, ite_eq_left h]
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with t ht
      rw [ite_eq_left ht.2]
    · rw [ContinuousWithinAt, ite_eq_right (not_lt.2 h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ite_eq_right (not_lt.2 (h.trans (le_of_lt ht)))]
  · rcases le_or_gt a g with h | h
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT a
      refine ⟨l - c, (hl.sub_const c).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ite_eq_left (lt_of_lt_of_le ht h)]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with t ht
      rw [ite_eq_right (not_lt.2 ht.1.le)]

/-- The path before `g`, measured from `c`, and 0 from `g` on. -/
def cut (g : ℝ≥0) (c : ℝ) (x : SP) : SP := ⟨fun t => if t < g then x.val t - c else 0, cadlag_cut g c x.2⟩

/-- The path on `[0,s)` up to its minimum. -/
def pre (s : ℝ≥0) (x : SP) : E := ((x.val 0 - mn s x, gm s x), cut (gm s x) (mn s x) x)

/-! ## Measurability -/

lemma meas_val : Measurable fun p : ℝ≥0 × SP => p.2.val p.1 := P143.measurable_joint

lemma meas_at (t : ℝ≥0) : Measurable fun x : SP => x.val t := P143.measurable_eval t

lemma meas_val' {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => (x a).val (t a) := meas_val.comp (ht.prodMk hx)

lemma meas_left' {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => Function.leftLim (x a).val (t a) := MoT.S32L5.measurable_cadLeft.comp (hx.prodMk ht)

lemma meas_mn' {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => mn (t a) (x a) := by
  unfold mn
  exact .iInf fun n => .ite (measurableSet_lt measurable_const ht) (meas_val' measurable_const hx) (meas_val' measurable_const hx)

lemma meas_gm' {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => gm (t a) (x a) := by
  unfold gm
  exact .iSup fun n => .ite ((measurableSet_lt measurable_const ht).inter
    (measurableSet_lt (meas_mn' ht hx) (meas_mn' measurable_const hx))) measurable_const measurable_const

lemma meas_path {X : Type*} [MeasurableSpace X] {x : X → SP} (h : ∀ t, Measurable fun a => (x a).val t) : Measurable x :=
  Measurable.subtype_mk (f := fun a => (x a).val) (Measurable.of_eval h)

lemma meas_cut' {X : Type*} [MeasurableSpace X] {g : X → ℝ≥0} {c : X → ℝ} {x : X → SP} (hg : Measurable g) (hc : Measurable c)
    (hx : Measurable x) : Measurable fun a => cut (g a) (c a) (x a) :=
  meas_path fun _ => .ite (measurableSet_lt measurable_const hg) ((meas_val' measurable_const hx).sub hc) measurable_const

lemma meas_pre' {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => pre (t a) (x a) :=
  (((meas_val' measurable_const hx).sub (meas_mn' ht hx)).prodMk (meas_gm' ht hx).coe_nnreal_real).prodMk
    (meas_cut' (meas_gm' ht hx) (meas_mn' ht hx) hx)

lemma back_val_all (q u : ℝ≥0) (x : SP) :
    (back q x).val u = if u < q then Function.leftLim x.val (q - u) - x.val q else x.val 0 - x.val u := by
  split_ifs with h
  · exact P143.back_val h x
  · rw [back, P143.neg_val]
    change -(P143.revFun q x.val u) = _
    rw [P143.revFun, ite_eq_right h]; ring

lemma meas_back' {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => back (t a) (x a) :=
  meas_path fun u => by
    simp only [back_val_all]
    exact .ite (measurableSet_lt measurable_const ht) ((meas_left' (ht.sub measurable_const) hx).sub (meas_val' ht hx))
      ((meas_val' measurable_const hx).sub (meas_val' measurable_const hx))

/-! ## The infimum -/

lemma bdd (s : ℝ≥0) (x : SP) : ∃ C, ∀ r ≤ s, C ≤ x.val r := by
  have h := (isBounded_image_of_isCadlag_of_isCompact x.2 (isCompact_Icc (a := (0 : ℝ≥0)) (b := s))).bddBelow
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun r hr => hC ⟨r, ⟨zero_le, hr⟩, rfl⟩⟩

lemma bdd_mn (s : ℝ≥0) (x : SP) : BddBelow (range fun n => if dq n < s then x.val (dq n) else x.val 0) := by
  obtain ⟨C, hC⟩ := bdd s x
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  split_ifs with h
  · exact hC _ h.le
  · exact hC _ zero_le

lemma le_mn_iff {s : ℝ≥0} (hs : 0 < s) {x : SP} {c : ℝ} : c ≤ mn s x ↔ ∀ r < s, c ≤ x.val r := by
  constructor
  · intro h r hr
    refine le_value_of x.2 hr fun u hu => ?_
    by_contra hc
    push Not at hc
    have h1 : ∀ᶠ v in 𝓝[>] u, x.val v < c := (x.2.isRightContinuous u).tendsto.eventually (gt_mem_nhds hc)
    obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu.2).1 h1
    obtain ⟨n, hn⟩ := exists_dq (lt_min hv hu.2)
    have h2 : x.val (dq n) < c := hsub ⟨hn.1, hn.2.trans_le (min_le_left _ _)⟩
    have h3 := h.trans (ciInf_le (bdd_mn s x) n)
    rw [ite_eq_left (hn.2.trans_le (min_le_right _ _))] at h3
    exact absurd h2 (not_lt.2 h3)
  · intro h
    refine le_ciInf fun n => ?_
    split_ifs with hn
    · exact h _ hn
    · exact h _ hs

lemma mn_le {s r : ℝ≥0} (h : r < s) (x : SP) : mn s x ≤ x.val r := (le_mn_iff (zero_le.trans_lt h)).1 le_rfl r h

lemma mn_le_left {s r : ℝ≥0} (h0 : 0 < r) (h : r ≤ s) (x : SP) : mn s x ≤ Function.leftLim x.val r :=
  le_leftLim_of x.2 h0 fun _ hu => mn_le (hu.2.trans_le h) x

lemma mn_anti {s t : ℝ≥0} (h0 : 0 < s) (h : s ≤ t) (x : SP) : mn t x ≤ mn s x :=
  (le_mn_iff h0).2 fun _ hr => mn_le (hr.trans_le h) x

lemma exists_lt_of_mn {s : ℝ≥0} (hs : 0 < s) {x : SP} {c : ℝ} (h : mn s x < c) : ∃ r < s, x.val r < c := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.2 ((le_mn_iff hs).2 hc))

/-- The minimum on `[0,s)` is taken at one time `g` only, inside, without a jump; not at `s`. -/
structure At (s : ℝ≥0) (x : SP) (g : ℝ≥0) : Prop where
  pos : 0 < g
  lt : g < s
  val : x.val g = mn s x
  left : Function.leftLim x.val g = mn s x
  gt : ∀ r < s, r ≠ g → mn s x < x.val r
  gtl : ∀ r, 0 < r → r ≤ s → r ≠ g → mn s x < Function.leftLim x.val r

/-- The infimum is a value or a left limit. -/
lemma attained {s : ℝ≥0} (hs : 0 < s) (x : SP) :
    ∃ g ≤ s, (g < s ∧ x.val g = mn s x) ∨ (0 < g ∧ Function.leftLim x.val g = mn s x) := by
  have h : ∀ n : ℕ, ∃ r < s, x.val r < mn s x + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_mn hs (lt_add_of_pos_right _ (by positivity))
  choose r hr hv using h
  obtain ⟨g, hg, φ, hφ, hl⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).tendsto_subseq fun n => ⟨zero_le, (hr n).le⟩
  have hv' : Tendsto (fun n => x.val (r (φ n))) atTop (𝓝 (mn s x)) := by
    have h1 : Tendsto (fun n => mn s x + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (mn s x + 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add _
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => mn_le (hr _) x) fun n => (hv _).le
  refine ⟨g, hg.2, ?_⟩
  by_cases hf : ∃ᶠ n in atTop, r (φ n) < g
  · right
    obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hf
    have h0 : 0 < g := zero_le.trans_lt (hψ' 0)
    have := leftNeBot h0
    refine ⟨h0, tendsto_nhds_unique ((x.2.tendsto_nhdsLT_leftLim g).comp ?_) (hv'.comp hψ.tendsto_atTop)⟩
    exact tendsto_nhdsWithin_iff.2 ⟨hl.comp hψ.tendsto_atTop, .of_forall hψ'⟩
  · left
    have hf' : ∀ᶠ n in atTop, g ≤ r (φ n) := by simpa using hf
    obtain ⟨n, hn⟩ := hf'.exists
    refine ⟨hn.trans_lt (hr _), tendsto_nhds_unique ?_ hv'⟩
    have h1 : Tendsto x.val (𝓝[≥] g) (𝓝 (x.val g)) := by
      have := x.2.isRightContinuous g
      exact continuousWithinAt_Ioi_iff_Ici.1 this
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hl, hf'⟩)

lemma At.gm_eq {s g : ℝ≥0} {x : SP} (h : At s x g) : gm s x = g := by
  have hb : ∀ n, (if dq n < s ∧ mn s x < mn (dq n) x then dq n else 0) ≤ g := by
    intro n
    split_ifs with hn
    · by_contra hc
      push Not at hc
      have := mn_le hc x
      rw [h.val] at this
      exact absurd hn.2 (not_lt.2 this)
    · exact zero_le
  refine le_antisymm (ciSup_le hb) (le_of_forall_lt fun c hc => ?_)
  obtain ⟨n, hn⟩ := exists_dq hc
  have h0 : 0 < dq n := zero_le.trans_lt hn.1
  have hs : dq n < s := hn.2.trans h.lt
  have hlt : mn s x < mn (dq n) x := by
    obtain ⟨a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := attained h0 x
    · rw [← h2]; exact h.gt a (h1.trans hs) (h1.trans hn.2).ne
    · rw [← h2]; exact h.gtl a h1 (ha.trans hs.le) (ha.trans_lt hn.2).ne
  refine hn.1.trans_le ((le_of_eq ?_).trans (le_ciSup ⟨g, by rintro _ ⟨m, rfl⟩; exact hb m⟩ n))
  exact (ite_eq_left ⟨hs, hlt⟩).symm

/-! ## Good paths -/

/-- What almost all Cauchy paths satisfy at all times. -/
structure Good (x : SP) : Prop where
  zero : ¬ FwdAt x.val 0 (x.val 0)
  link : NoLink x.val
  fwd : ∀ t, Function.leftLim x.val t ≠ x.val t → ¬ FwdAt x.val t (x.val t)
  back : ∀ t, Function.leftLim x.val t ≠ x.val t → ¬ BackAt x.val t (Function.leftLim x.val t)

lemma Good.at {x : SP} (h : Good x) {s : ℝ≥0} (hs : 0 < s) (hl : Function.leftLim x.val s ≠ mn s x) : ∃ g, At s x g := by
  obtain ⟨g, hg, hv⟩ := attained hs x
  have hgs : g < s := by
    rcases hv with hv | hv
    · exact hv.1
    · refine lt_of_le_of_ne hg fun e => hl ?_
      rw [← e] at hv ⊢; exact hv.2
  have hF : FwdAt x.val g (mn s x) := ⟨s, hgs, fun r hr => mn_le hr.2 x⟩
  have hB : 0 < g → BackAt x.val g (mn s x) := fun h0 => ⟨0, h0, fun r hr => mn_le (hr.2.trans hgs) x⟩
  have h0 : 0 < g := by
    rcases eq_or_lt_of_le (zero_le (a := g)) with e | e
    · subst e
      rcases hv with hv | hv
      · exact absurd (hv.2 ▸ hF) h.zero
      · exact hv.1
    · exact e
  have heq : Function.leftLim x.val g = x.val g := by
    by_contra hne
    rcases hv with hv | hv
    · exact h.fwd g hne (hv.2 ▸ hF)
    · exact h.back g hne (hv.2 ▸ hB h0)
  have hvg : x.val g = mn s x := by
    rcases hv with hv | hv
    · exact hv.2
    · rw [← heq]; exact hv.2
  have huniq : ∀ r < s, r ≠ g → ¬ Val x.val r (mn s x) := by
    intro r hr hne hv'
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact h.link r g _ h' hv' (Or.inl hvg) fun u hu => mn_le (hu.2.trans hgs) x
    · exact h.link g r _ h' (Or.inl hvg) hv' fun u hu => mn_le (hu.2.trans hr) x
  refine ⟨g, h0, hgs, hvg, heq.trans hvg, fun r hr hne => ?_, fun r h0 hr hne => ?_⟩
  · exact lt_of_le_of_ne (mn_le hr x) fun e => huniq r hr hne (Or.inl e.symm)
  · refine lt_of_le_of_ne (mn_le_left h0 hr x) fun e => ?_
    rcases eq_or_lt_of_le hr with e' | e'
    · subst e'; exact hl e.symm
    · exact huniq r e' hne (Or.inr e.symm)

/-- The jumps below the infimum: the ends of the excursions above the running infimum. -/
def D (x : SP) : Set ℝ≥0 := {d | 0 < d ∧ x.val d < mn d x}

lemma Good.at_D {x : SP} (h : Good x) {d : ℝ≥0} (hd : d ∈ D x) : ∃ g, At d x g := by
  refine h.at hd.1 fun e => ?_
  refine h.back d ?_ (e ▸ ⟨0, hd.1, fun r hr => mn_le hr.2 x⟩)
  rw [e]; exact hd.2.ne'

end CriticalFK.P456
