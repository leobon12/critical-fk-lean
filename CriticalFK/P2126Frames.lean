import CriticalFK.P2126Pool
import CriticalFK.P1192Gap2

/-! P2126: the eligible intervals of all callers of a chart, given one key. The number of the target of a caller is in the limit the
first label of the key inside of its arc; so the seeds which a free label may have converge to the complement of finitely many arcs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2126
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {bound : ℕ} {s : ChartScales}

theorem surely_all {ι : Type*} {S : Set ι} (hS : S.Finite) {A : ι → ℕ → Ω × MosaicMarks → Prop}
    (h : ∀ i ∈ S, Surely p c bound s (A i)) : Surely p c bound s fun j z => ∀ i ∈ S, A i j z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact surely_always fun j z i hi => absurd hi (notMem_empty i)
  | insert _ _ ih =>
    refine ((h _ (mem_insert _ _)).and (ih fun i hi => h i (mem_insert_of_mem _ hi))).mono fun j z hz i hi => ?_
    rcases mem_insert_iff.1 hi with rfl | hi
    · exact hz.1
    · exact hz.2 i hi

theorem surely_real (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) :
    Surely p c bound s fun j z => c.Realized (p.finite j z.1) (p.scale j) z.2 :=
  surely_of_key h hc B (T := fun _ _ => True) (fun _ => .of_forall fun _ => trivial) fun _ _ => .of_forall fun _ _ _ h _ => h

/-- A continuous reading of the scales converges. -/
theorem surely_scale (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) {f : ChartScales → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) : Surely p c bound s fun j z => |f (finiteScales c (p.finite j z.1) (p.scale j) z.2) - f s| < ε :=
  surely_of_key h hc B (T := fun _ _ => True) (fun _ => .of_forall fun _ => trivial) fun σ hσ => by
    filter_upwards [((hf.tendsto s).comp hσ).eventually (Metric.ball_mem_nhds _ hε)] with j hj z _ _ hz
    rw [hz]; exact hj

theorem surely_large (h : IsBlockExtraction p F L) (K : ℝ) : Surely p c bound s fun j _ => K < p.scale j := fun κ _ => by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.1.1.1.eventually_gt_atTop K] with j hj
  simp [hj]

/-- Two readings which converge surely, and a function which is continuous at the limit. -/
theorem surely_two {X Y : ℕ → Ω × MosaicMarks → ℝ} {a b : ℝ} (hX : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => |X j z - a| < ε)
    (hY : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => |Y j z - b| < ε) {f : ℝ × ℝ → ℝ} (hf : ContinuousAt f (a,b)) {ε : ℝ} (hε : 0 < ε) :
    Surely p c bound s fun j z => |f (X j z,Y j z) - f (a,b)| < ε := by
  obtain ⟨η,hη,hb⟩ := Metric.continuousAt_iff.1 hf ε hε
  refine ((hX η hη).and (hY η hη)).mono fun j z hz => hb (x := (_,_)) ?_
  rw [Prod.dist_eq]
  exact max_lt hz.1 hz.2

theorem chart_finite (c : FiniteChartCode) : (chartCallers c).Finite := by
  refine ((mosaicRequests c.key.requests).toFinset.finite_toSet.biUnion fun r _ => (List.finite_toSet r.address.inits)).subset ?_
  rintro a ⟨r,hr,ha⟩
  exact mem_biUnion (by simpa using hr) (by simpa using ha)

theorem callers_chart {a : S12.Address} (ha : a ∈ P1302.callers c) : a ∈ chartCallers c := by
  obtain ⟨r,hr,h⟩ := P1596.mem_callers.1 ha
  exact ⟨r,hr,(P1596.mem_ancestors.1 h).1⟩

/-- The caller a starts with a sweep of the chart. -/
def Swept (c : FiniteChartCode) (a : S12.Address) : Prop := ∃ u, MosaicRequest.sweep a .start u ∈ mosaicRequests c.key.requests

theorem Swept.chart {a : S12.Address} (h : Swept c a) : a ∈ chartCallers c := by
  obtain ⟨u,h⟩ := h
  exact ⟨_,h,List.prefix_rfl⟩

theorem Swept.reads {a : S12.Address} (h : Swept c a) : P1302.readsTarget c a := by
  obtain ⟨u,h⟩ := h
  exact ⟨_,h,rfl,by simp,by simp⟩

theorem birth_some {a : S12.Address} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {v} (h : birthPoint a x P m = some v) :
    ∃ d, mosaicCaller x a = some d ∧ v = (d,d.disk.boundary.rotate d.sourceIndex) := by
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨d,hd,(Option.some.inj h).symm⟩

section
variable (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) {g : S12.Address → EntryFrame}
  (hg : ∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a))

include hg in
theorem surely_near {η : ℝ} (hη : 0 < η) : Surely p c bound s fun j z => ∀ a ∈ chartCallers c, ∃ d, mosaicCaller (p.finite j z.1) a = some d ∧
    PointNear η (p.scale j) (p.finite j z.1) (d,d.disk.boundary.rotate d.sourceIndex) (g a) :=
  surely_all (chart_finite c) fun a ha => ((hg a ha).2.2 η hη).mono fun j z ⟨v,h1,h2⟩ => by
    obtain ⟨d,hd,rfl⟩ := birth_some h1
    exact ⟨d,hd,h2⟩

/-- Limit of the length of the old rim, in units of P. -/
def width (g : S12.Address → EntryFrame) (a : S12.Address) : ℝ := (g a).size * (g a).slope

include hg in
theorem width_pos {a : S12.Address} (ha : a ∈ chartCallers c) : 0 < width g a := mul_pos (hg a ha).1 (hg a ha).2.1.1.2.2.2.2.1

def rimLength (x : PalmSample) (a : S12.Address) : ℕ := ((mosaicCaller x a).map fun d => d.originalRim.length).getD 0

theorem rimLength_eq {x : PalmSample} {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : rimLength x a = d.originalRim.length := by
  simp [rimLength, hd]

include hg in
theorem surely_width {a : S12.Address} (ha : a ∈ chartCallers c) {ε : ℝ} (hε : 0 < ε) :
    Surely p c bound s fun j z => |(rimLength (p.finite j z.1) a : ℝ) / p.scale j - width g a| < ε := by
  let l : ℕ → Ω × MosaicMarks → ℝ := fun j z => (((mosaicCaller (p.finite j z.1) a).map fun d => d.disk.boundary.length).getD 0 : ℕ)
  have h1 : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => |l j z / p.scale j - (g a).size| < ε := fun ε hε =>
    (surely_near hg hε).mono fun j z hz => by
      obtain ⟨d,hd,hn⟩ := hz a ha
      have := hn.2.2.1
      simp only [List.length_rotate] at this
      simpa [l, hd] using this
  have h2 : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => |(rimLength (p.finite j z.1) a : ℝ) / l j z - (g a).slope| < ε := fun ε hε =>
    (surely_near hg hε).mono fun j z hz => by
      obtain ⟨d,hd,hn⟩ := hz a ha
      obtain ⟨-,-,-,-,lo,n,st,-,-,-,-,-,-,-,h7⟩ := hn
      simp only [List.length_rotate] at h7
      simpa [l, hd, rimLength_eq hd] using h7
  have h3 := surely_two h1 h2 (f := fun q => q.1 * q.2) (continuous_fst.mul continuous_snd).continuousAt hε
  refine (h3.and (h1 _ (half_pos (hg a ha).1))).mono fun j z ⟨hz,hz'⟩ => ?_
  have hl : l j z ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_sub, abs_neg, abs_of_pos (hg a ha).1] at hz'
    linarith [(hg a ha).1]
  have e : l j z / p.scale j * ((rimLength (p.finite j z.1) a : ℝ) / l j z) = (rimLength (p.finite j z.1) a : ℝ) / p.scale j := by
    field_simp
  dsimp only at hz
  rwa [e] at hz

include h hg in
/-- The rims are long. -/
theorem surely_long {a : S12.Address} (ha : a ∈ chartCallers c) {ε : ℝ} (hε : 0 < ε) :
    Surely p c bound s fun j z => 0 < rimLength (p.finite j z.1) a ∧ 1 / (rimLength (p.finite j z.1) a : ℝ) < ε := by
  have hw := width_pos hg ha
  refine ((surely_width hg ha (half_pos hw)).and (surely_large h (max 0 (2 / (width g a * ε))))).mono fun j z ⟨h1,h2⟩ => ?_
  have hP : 0 < p.scale j := (le_max_left _ _).trans_lt h2
  have h3 : width g a / 2 * p.scale j < rimLength (p.finite j z.1) a := by
    have := (abs_lt.1 h1).1
    rw [← lt_div_iff₀ hP]; linarith
  have h4 : 1 / ε < width g a / 2 * p.scale j := by
    have := (le_max_right _ _).trans_lt h2
    rw [div_lt_iff₀ (by positivity)] at this
    rw [div_lt_iff₀ hε]; linarith
  have h5 : (0:ℝ) < rimLength (p.finite j z.1) a := lt_trans (by positivity) h3
  refine ⟨by exact_mod_cast h5,?_⟩
  exact (one_div_lt h5 hε).2 (h4.trans h3)

/-- Limit of the label k of the pool born at a, if it is in the key. -/
def place (c : FiniteChartCode) (s : ChartScales) (g : S12.Address → EntryFrame) (a : S12.Address) (k : ℕ)   : ℝ := P1192.markOf c a (k+1) s / width g a

include h hc B hg in
theorem surely_place {a : S12.Address} (ha : a ∈ chartCallers c) {k : ℕ} (hk : (a,k+1) ∈ c.key.marks) {ε : ℝ} (hε : 0 < ε) :
    Surely p c bound s fun j z => |poolLabel (p.finite j z.1) a k - place c s g a k| < ε := by
  have h1 := surely_two (fun ε hε => surely_scale h hc B (markOf_continuous c a (k+1)) hε) (fun ε hε => surely_width hg ha hε)
    (f := fun q => q.1 / q.2) (continuousAt_fst.div continuousAt_snd (width_pos hg ha).ne') hε
  refine ((h1.and (surely_near hg one_pos)).and (surely_large h 0)).mono fun j z ⟨⟨h2,h3⟩,hP⟩ => ?_
  obtain ⟨d,hd,-⟩ := h3 a ha
  have hP : p.scale j ≠ 0 := ne_of_gt hP
  dsimp only at h2
  rw [mark_read hk, div_div_div_cancel_right₀ hP, rimLength_eq hd] at h2
  rw [label_mark hd]
  exact h2

/-- Limit of the number of the target: the first label of the key inside of the arc. -/
def aim (c : FiniteChartCode) (s : ChartScales) (g : S12.Address → EntryFrame) (a : S12.Address) : ℕ :=
  sInf {i | ((g a).pool,i+1) ∈ c.key.marks ∧ place c s g (g a).pool i ∈ Ioo (g a).lo (g a).hi}

end
end CriticalFK.P2126
