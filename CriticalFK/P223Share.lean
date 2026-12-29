import CriticalFK.P223Keys
import CriticalFK.P223Coupling
import CriticalFK.P223GoodDisk

/-! P223: the two sharing relations of the slots of a good base. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11 S04

section
variable {q : QuantumChart} {D V U : Window}

/-- A rim point of the disk goes to a rim point of the caller. -/
theorem rim_point (h : Fits q D) {z : ℂ} (hz : ‖z‖ = 1) {v : ℂ} (hv : q.embed z = pt v) : v ∈ frontier (points D) := by
  have hzc : z ∈ cB := mem_cB.2 hz.le
  rw [frontier, show interior (points D) = points D from D.isOpen.interior_eq]
  constructor
  · refine mem_closure_iff.2 fun o ho hvo => ?_
    have h1 : IsOpen (q.embed ⁻¹' (pt '' o)) := (OnePoint.isOpenEmbedding_coe.isOpenMap o ho).preimage q.continuous_embed
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hzc _ h1 (show q.embed z ∈ pt '' o from hv ▸ ⟨v, hvo, rfl⟩)
    obtain ⟨x, hx, e⟩ := hu1
    exact ⟨x, hx, h.mem_iff.1 ⟨u, hu2, e.symm⟩⟩
  · intro hvD
    obtain ⟨u, hu, e⟩ := h.mem_iff.2 hvD
    have := h.2 (D_cB hu) hzc (e.trans hv.symm)
    rw [this] at hu
    exact absurd (mem_D.1 hu) (by rw [hz]; exact lt_irrefl _)

theorem circle_norm {z : ℂ} (h : z ∈ boundaryCircle) : ‖z‖ = 1 := h

theorem rim_off (h : Fits q D) {ν : Measure ℂ} {s : ℝ} (hν : CircleLength ν s)
    (hV : ¬ (frontier (points D) ∩ points V).Nonempty) : ν.map q.embed (onSphere V) = 0 := by
  rw [Measure.map_apply (embed_meas q) (open_on V).measurableSet]
  refine measure_mono_null (fun z hz => ?_) hν.1
  intro hzc
  obtain ⟨v, hv, e⟩ := hz
  exact hV ⟨v, rim_point h (circle_norm hzc) e.symm, hv⟩

theorem rim_full (h : Fits q D) {ν : Measure ℂ} {s : ℝ} (hν : CircleLength ν s) (hU : closure (points D) ⊆ points U) :
    (ν.map q.embed).restrict (onSphere U) = ν.map q.embed := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  refine (ae_map_iff (embed_meas q).aemeasurable (open_on U).measurableSet).2 ?_
  have h0 : ν {z | z ∈ boundaryCircle ∧ q.embed z = pole} = 0 := by
    haveI : NullSingletonClass ν := ⟨hν.2.2.1⟩
    refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) ν
    exact h.2 (mem_cB.2 (circle_norm hx.1).le) (mem_cB.2 (circle_norm hy.1).le) (hx.2.trans hy.2.symm)
  have h1 : ∀ᵐ z ∂ν, z ∈ boundaryCircle := by
    have := compl_mem_ae_iff.2 hν.1; rwa [compl_compl] at this
  filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h0] with z hz hz'
  rcases hq : q.embed z with _ | v
  · exact absurd ⟨hz, hq⟩ hz'
  · exact ⟨v, hU (rim_point h (circle_norm hz) hq).1, rfl⟩

end

/-! ### The relations -/

variable (d : DepthReader) (L : LiftFamily)

def Eq₁ (U : Window) (b : ComparisonBase) (i j : Slot) : Prop :=
  Prs d L b i ∧ Prs d L b j ∧ closure (points (rd d L b i).node.domain) ⊆ points U ∧ SameCaller (rd d L b i) (rd d L b j)

def Eq₂ (V : Window) (b : ComparisonBase) (i j : Slot) : Prop :=
  Prs d L b i ∧ Prs d L b j ∧ (frontier (points (rd d L b i).node.domain) ∩ points V).Nonempty ∧
    key V (rd d L b i) = key V (rd d L b j)

/-- What holds for almost every base. -/
structure BaseOK (U : Window) (p q : Sph) (b : ComparisonBase) : Prop where
  gb : GoodB L b
  ring : ∀ s, RingSeparates (b.scalar s) (b.roots s) p q
  liou : ∀ s, restrictField U (b.liouville s) = restrictField U (b.liouville 0)
  chart : ∀ s n, Present d b s n → ValidQuantumChart d b s n
  disk : ∀ s n, Present d b s n → GoodDisk (b.quantum s n).disk

variable {d L} {V U : Window} {p₀ q₀ : Sph} {b : ComparisonBase}

theorem same_sep {s n m : ℕ} (h₁ : Prs d L b (s, n)) (h₂ : Prs d L b (s, m)) (h : SameCaller (rd d L b (s, n)) (rd d L b (s, m))) :
    n = m := by
  rcases lt_trichotomy n m with hl | hl | hl
  · exact absurd h (h₂.2 n hl h₁.1)
  · exact hl
  · exact absurd ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩ (h₁.2 m hl h₂.1)

theorem key_points {C C' : UnroutedCaller} (h : key V C = key V C') :
    points C.node.domain ∩ points V = points C'.node.domain ∩ points V :=
  congrArg (fun W : Window => points W) (Prod.ext_iff.1 h).1

theorem callerAt_of (hb : GoodB L b) {i : Slot} (h : Cn d L b i) : ∃ W,
    CallerAt d (b.scalar i.1) (b.roots i.1) (callerIndex i.2).1 (if (callerIndex i.2).2.1 then Side.left else Side.right)
      (callerIndex i.2).2.2 W := by
  obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 h.1
  have e : cwall (b.scalar i.1) (callerIndex i.2).1 = W := by simp [cwall, selectedWall, hW]
  refine ⟨W, hW, e ▸ h.2.1, e ▸ h.2.2.1, ?_⟩
  rw [← model_eq d (hb.lift i.1) hW]; exact h.2.2.2

theorem from_rd (hb : GoodB L b) {i : Slot} (h : Cn d L b i) :
    callerFrom d (b.scalar i.1) (b.roots i.1) (callerIndex i.2).1 (if (callerIndex i.2).2.1 then Side.left else Side.right)
      (callerIndex i.2).2.2 = rd d L b i := slot_eq hb h

theorem frontier_key {C C' : UnroutedCaller} (h : key V C = key V C') {y : ℂ} (hy : y ∈ frontier (points C.node.domain))
    (hyV : y ∈ points V) : ∃ k, y ∈ (P201.bl k : Set ℂ) ∧
      points C.node.domain ∩ (P201.bl k : Set ℂ) = points C'.node.domain ∩ (P201.bl k : Set ℂ) := by
  obtain ⟨k, hk, hkV⟩ := P201.exists_bl V.isOpen hyV
  have e := key_points h
  refine ⟨k, hk, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(e.subset ⟨h1, hkV h2⟩).1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(e.symm.subset ⟨h1, hkV h2⟩).1, h2⟩

theorem eq₂_symm {i j : Slot} (h : Eq₂ d L V b i j) : Eq₂ d L V b j i := by
  obtain ⟨h1, h2, ⟨y, hy, hyV⟩, hk⟩ := h
  obtain ⟨k, hyk, e⟩ := frontier_key hk hy hyV
  exact ⟨h2, h1, ⟨y, frontier_germ e hy hyk, hyV⟩, hk.symm⟩

theorem eq₂_sep (hb : BaseOK d L U p₀ q₀ b) {s n m : ℕ} (h : Eq₂ d L V b (s, n) (s, m)) : n = m := by
  obtain ⟨h1, h2, ⟨y, hy, hyV⟩, hk⟩ := h
  obtain ⟨k, hyk, e⟩ := frontier_key hk hy hyV
  obtain ⟨W₁, c₁⟩ := callerAt_of hb.gb h1.1
  obtain ⟨W₂, c₂⟩ := callerAt_of hb.gb h2.1
  obtain ⟨R, hR, hRp, -⟩ := hb.ring s
  have e1 := from_rd hb.gb h1.1
  have e2 := from_rd hb.gb h2.1
  have hf : (callerIndex n).2.2 = [] ↔ (callerIndex m).2.2 = [] := by
    have h3 := (Prod.ext_iff.1 hk).2
    have h4 : (rd d L b (s, n)).kind = 0 ↔ (rd d L b (s, m)).kind = 0 := decide_eq_decide.1 h3
    exact kind_zero.symm.trans (h4.trans kind_zero)
  refine same_sep h1 h2 ?_
  rw [← e1, ← e2]
  exact caller_inj (hb.gb.good s) hR hRp c₁ c₂ (i := k) (y := y) (by rw [e1, e2]; exact e) (by rw [e1]; exact hy) hyk hf

theorem fits_of (hb : BaseOK d L U p₀ q₀ b) {i : Slot} (h : Prs d L b i) : Fits (qu b i) (rd d L b i).node.domain := by
  have h1 := hb.chart i.1 i.2 ((present_iff hb.gb i).2 h)
  rw [← slot_eq hb.gb h.1]
  exact ⟨h1.1, h1.2.1⟩

theorem local_len (hb : BaseOK d L U p₀ q₀ b) {O : Window} (hOU : O ≤ U) {i j : Slot} (hi : Prs d L b i) (hj : Prs d L b j)
    (h : points (rd d L b i).node.domain ∩ points O = points (rd d L b j).node.domain ∩ points O) :
    (rimOf b i).restrict (onSphere O) = (rimOf b j).restrict (onSphere O) := by
  have pi := (present_iff hb.gb i).2 hi
  have pj := (present_iff hb.gb j).2 hj
  have hl : restrictField O (b.liouville i.1) = restrictField O (b.liouville j.1) := by
    have e : restrictField U (b.liouville i.1) = restrictField U (b.liouville j.1) := (hb.liou _).trans (hb.liou _).symm
    have r : ∀ k : PlaneField, restrictField O k = restrictField O (restrictField U k) := fun k =>
      (Lib.N21_2.restrictField_trans hOU le_top k).symm
    rw [r (b.liouville i.1), r (b.liouville j.1), e]
  exact length_local (fits_of hb hi) (fits_of hb hj) h (hb.chart _ _ pi).2.2 (hb.chart _ _ pj).2.2 hl (hb.disk _ _ pi) (hb.disk _ _ pj)

/-- **The geometry supplies what the coupling needs.** -/
theorem shares (hb : BaseOK d L U p₀ q₀ b) (hVU : V ≤ U) :
    Shares b (onSphere V) (Prs d L b) (Eq₁ d L U b) (Eq₂ d L V b) where
  s1 := fun i j h => ⟨h.2.1, h.1, h.2.2.2.1 ▸ h.2.2.1,
    h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩
  t1 := fun i j k h h' => ⟨h.1, h'.2.1, h.2.2.1, h.2.2.2.1.trans h'.2.2.2.1, h.2.2.2.2.1.trans h'.2.2.2.2.1,
    h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1, h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2⟩
  s2 := fun i j h => eq₂_symm h
  t2 := fun i j k h h' => ⟨h.1, h'.2.1, h.2.2.1, h.2.2.2.trans h'.2.2.2⟩
  sep1 := fun s n m h => same_sep h.1 h.2.1 h.2.2.2
  sep2 := fun s n m h => eq₂_sep hb h
  pr1 := fun i j h => h.1
  pr2 := fun i j h => h.1
  good := fun i h => by
    have hp := (present_iff hb.gb i).2 h
    obtain ⟨s, hs, hc⟩ := (hb.disk _ _ hp).circle
    exact ⟨(hb.chart _ _ hp).2.1, s, hs, hc⟩
  m1 := fun i j h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨s, -, hc⟩ := (hb.disk _ _ ((present_iff hb.gb i).2 h1)).circle
    obtain ⟨t, -, hc'⟩ := (hb.disk _ _ ((present_iff hb.gb j).2 h2)).circle
    have h5 := local_len hb le_rfl h1 h2 (by rw [h4.1])
    have e1 : (rimOf b i).restrict (onSphere U) = rimOf b i := rim_full (fits_of hb h1) hc h3
    have e2 : (rimOf b j).restrict (onSphere U) = rimOf b j := rim_full (fits_of hb h2) hc' (h4.1 ▸ h3)
    rwa [e1, e2] at h5
  m2 := fun i j h => local_len hb hVU h.1 h.2.1 (key_points h.2.2.2)
  r12 := fun i j h h' => ⟨h.1, h.2.1, h'.2.2.1, by unfold key; rw [h.2.2.2.1, h.2.2.2.2.2.1]⟩
  off := fun i h h' => by
    obtain ⟨s, -, hc⟩ := (hb.disk _ _ ((present_iff hb.gb i).2 h)).circle
    exact rim_off (fits_of hb h) hc fun hn => h' ⟨h, h, hn, rfl⟩

theorem meas_eq₁ (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n)) (i j : Slot) :
    MeasurableSet {b | Eq₁ d L U b i j} := by
  have a1 : MeasurableSet {b | Prs d L b i} := meas_prs hs hh hL i
  have a2 : MeasurableSet {b | Prs d L b j} := meas_prs hs hh hL j
  have m : Measurable fun b => (rd d L b i).node.domain := meas_dom hs hh hL i
  have a3 : MeasurableSet {b | closure (points (rd d L b i).node.domain) ⊆ points U} := m (measurable_closure_sub U)
  have a4 : MeasurableSet {b | SameCaller (rd d L b i) (rd d L b j)} := meas_same hs hh hL i j
  exact a1.inter (a2.inter (a3.inter a4))

theorem meas_eq₂ (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n)) (i j : Slot) :
    MeasurableSet {b | Eq₂ d L V b i j} := by
  have a1 : MeasurableSet {b | Prs d L b i} := meas_prs hs hh hL i
  have a2 : MeasurableSet {b | Prs d L b j} := meas_prs hs hh hL j
  have m : Measurable fun b => (rd d L b i).node.domain := meas_dom hs hh hL i
  have a3 : MeasurableSet {b | (frontier (points (rd d L b i).node.domain) ∩ points V).Nonempty} :=
    m (measurable_frontier_hit V.isOpen)
  have a4 : MeasurableSet {b | key V (rd d L b i) = key V (rd d L b j)} := meas_key hs hh hL V i j
  exact a1.inter (a2.inter (a3.inter a4))

end CriticalFK.P223
