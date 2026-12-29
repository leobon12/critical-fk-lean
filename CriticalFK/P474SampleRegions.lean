import CriticalFK.P106Clock
import CriticalFK.P114Coord
import CriticalFK.P110Bad
import CriticalFK.P100Region

/-! Joint geometric readouts for varying marked parents. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

structure RawSamples (X : Type) [MeasurableSpace X] where
  disk : X → MarkedD
  geo : X → Geometry
  disk_meas : Measurable disk
  geo_meas : Measurable geo
  marks : ∀ x, P112.Marks (disk x)
  gen : ∀ x, P106.Gen (geo x)

namespace RawSamples
variable {X : Type} [MeasurableSpace X] (P : RawSamples X)

theorem trace_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => parentTrace (P.disk x) (P.geo x) (T x) := by
  have he : (fun x => parentTrace (P.disk x) (P.geo x) (T x)) =
      fun x => P110.Mo (P.disk x).1.2 (P101.mid (P.disk x).1.2 (P.disk x).2)
        (P106.En (P.geo x) (T x)) := by
    funext x
    rw [P112.trace_eq (P.marks x) (P.gen x).tame, P106.En_eq (P.gen x).ok]
  rw [he]
  have hx : Measurable fun x => (P.disk x).1.2 := P.disk_meas.fst.snd
  have hy : Measurable fun x => (P.disk x).2 := P.disk_meas.snd
  have hm := P101.measurable_mid.comp (hx.prodMk hy)
  have hz := P106.En_meas' P.geo_meas hT
  exact P110.measurable_mo hx hm hz

theorem complement_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => win (complementAt (P.disk x) (P.geo x) (T x)) := by
  have hm : Measurable fun x => win ((fun u : ℝ≥0 =>
      parentTrace (P.disk x) (P.geo x) (u * T x)) '' Icc 0 1)ᶜ :=
    MoT.S05M2.measurable_off_image isCompact_Icc
    (fun x => ((P103.parentTrace_continuous (P.disk x) (P.gen x).tame).comp
      (continuous_id.mul continuous_const)).continuousOn)
    (fun t _ => P.trace_meas (measurable_const.mul hT))
  have h := P106.measurable_inter (measurable_const (a := win IGBlueprint.D)) hm
  convert h using 2 with x
  apply TopologicalSpace.Opens.ext
  have he : (fun u : ℝ≥0 => parentTrace (P.disk x) (P.geo x) (u * T x)) '' Icc 0 1 =
      parentTrace (P.disk x) (P.geo x) '' Icc 0 (T x) := by
    rw [← image_image]
    congr 1
    simpa using Set.image_mul_right_Icc (show (0 : ℝ≥0) ≤ 1 from zero_le)
      (show (0 : ℝ≥0) ≤ T x from zero_le)
  change interior (complementAt (P.disk x) (P.geo x) (T x)) =
    interior IGBlueprint.D ∩ interior ((fun u : ℝ≥0 =>
      parentTrace (P.disk x) (P.geo x) (u * T x)) '' Icc 0 1)ᶜ
  rw [← interior_inter, he]
  rfl

def half (x : X) (q : ℂ) : ℂ :=
  P110.Mi (P.disk x).1.2 (P101.mid (P.disk x).1.2 (P.disk x).2) q

theorem half_meas (q : ℂ) : Measurable fun x => P.half x q := by
  unfold half P110.Mi
  have hm := P101.measurable_mid.comp (P.disk_meas.fst.snd.prodMk P.disk_meas.snd)
  exact (hm.mul (P.disk_meas.fst.snd.sub_const q)).div
    (measurable_const.sub (P.disk_meas.fst.snd.mul (hm.pow_const 2)))

theorem half_mem {q : ℂ} (hq : q ∈ IGBlueprint.D) (x : X) :
    P.half x q ∈ QuantumZipper.H :=
  P110.mi_im (P.marks x).1 (P101.mid_norm _ _)
    (P101.mid_im (P.marks x).1 (P.marks x).2.1 (P.marks x).2.2)
    (mem_ball_zero_iff.1 hq)

theorem ma_half {q : ℂ} (hq : q ∈ IGBlueprint.D) (x : X) :
    P114.Ma (P.disk x) (P.half x q) = q := by
  apply P110.mo_mi (P.marks x).1 (P101.mid_norm _ _)
    (P101.mid_im (P.marks x).1 (P.marks x).2.1 (P.marks x).2.2)
  rw [P101.mid_sq (P.marks x).1 (P.marks x).2.1]
  intro he
  have hq' := mem_ball_zero_iff.1 hq
  rw [he, (P.marks x).2.1] at hq'
  exact (lt_irrefl 1) hq'

theorem target_iff {q : ℂ} (hq : q ∈ IGBlueprint.D) (x : X) (t : ℝ≥0) :
    q ∈ targetComponent (P.disk x) (P.geo x) t ↔ P.half x q ∈ P106.DW (P.geo x) t := by
  rw [P114.target_ma (P.marks x) (P.gen x), P106.DW_eq (P.gen x)]
  constructor
  · rintro ⟨a, ha, he⟩
    have := (P114.ma_bij (P.marks x)).injOn ha.1 (P.half_mem hq x)
      (he.trans (P.ma_half hq x).symm)
    rwa [← this]
  · exact fun ha => ⟨_, ha, P.ma_half hq x⟩

def birth (q : ℂ) (x : X) : ℝ≥0∞ :=
  ⨅ n : ℕ, if P.half x q ∈ P106.DW (P.geo x) (rationalTime n)
    then ⊤ else (rationalTime n : ℝ≥0∞)

theorem birth_meas (q : ℂ) : Measurable (P.birth q) := by
  refine Measurable.iInf fun n => ?_
  exact Measurable.ite
    (P106.measurableSet_DW P.geo_meas measurable_const (P.half_meas q))
    measurable_const measurable_const

theorem birth_eq {q : ℂ} (hq : q ∈ IGBlueprint.D) (x : X) :
    birthTime (P.disk x) (P.geo x) q = P.birth q x := by
  refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun s => ?_)
  · split_ifs with hn
    · exact le_top
    · exact iInf_le_of_le ⟨rationalTime n, fun k => hn ((P.target_iff hq x _).1 k)⟩ le_rfl
  · obtain ⟨s, hs⟩ := s
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    have h1' : s < c' := by exact_mod_cast h1
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1')
    refine (iInf_le _ n).trans_lt ?_
    rw [ite_eq_right (fun k => hs (P103.target_antitone _ _ hn.1.le
      ((P.target_iff hq x _).2 k)))]
    exact lt_of_lt_of_le (by exact_mod_cast hn.2) h2.le

def rawTime (q : ℂ) (x : X) : ℝ≥0 := (P.birth q x).toNNReal
theorem rawTime_meas (q : ℂ) : Measurable (P.rawTime q) := (P.birth_meas q).ennreal_toNNReal

def off (q : ℂ) (x : X) : Window :=
  win (complementAt (P.disk x) (P.geo x) (P.rawTime q x))
theorem off_meas (q : ℂ) : Measurable (P.off q) := P.complement_meas (P.rawTime_meas q)

def region (q : ℂ) (x : X) : Window := MoT.S05M2.cpt (P.off q x) q
theorem region_meas (q : ℂ) : Measurable (P.region q) :=
  MoT.S05M2.measurable_cpt.comp ((P.off_meas q).prodMk measurable_const)

theorem region_eq {q : ℂ} (hq : q ∈ IGBlueprint.D) (x : X) :
    points (P.region q x) = bornRegion (P.disk x) (P.geo x) q := by
  unfold region off rawTime bornRegion
  rw [← P.birth_eq hq x]
  change connectedComponentIn (interior _) q = connectedComponentIn _ q
  have ho : IsOpen (complementAt (P.disk x) (P.geo x)
      (birthTime (P.disk x) (P.geo x) q).toNNReal) :=
    Metric.isOpen_ball.sdiff
      (isCompact_Icc.image (P103.parentTrace_continuous _ (P.gen x).tame)).isClosed
  rw [ho.interior_eq]

def valid (n : ℕ) (x : X) : Prop :=
  rationalPoint n ∈ IGBlueprint.D ∧ P.birth (rationalPoint n) x < ⊤ ∧
    rationalPoint n ∈ points (P.region (rationalPoint n) x) ∧
    (∀ m < n, rationalPoint m ∉ points (P.region (rationalPoint n) x)) ∧
    P.half x (rationalPoint n) ∉ P106.DW (P.geo x) (P.rawTime (rationalPoint n) x)

theorem valid_meas (n : ℕ) : MeasurableSet {x | P.valid n x} := by
  have h (m : ℕ) : MeasurableSet {x | rationalPoint m ∈ points (P.region (rationalPoint n) x)} :=
    ((P.region_meas _).prodMk measurable_const) MoT.S05M2.meas_mem
  have hf : MeasurableSet {x | ∀ m < n, rationalPoint m ∉ points (P.region (rationalPoint n) x)} := by
    have he : {x | ∀ m < n, rationalPoint m ∉ points (P.region (rationalPoint n) x)} =
        ⋂ m, ⋂ _ : m < n, {x | rationalPoint m ∈ points (P.region (rationalPoint n) x)}ᶜ := by
      ext x; simp
    rw [he]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (h m).compl
  refine (MeasurableSet.const _).inter (((P.birth_meas _) measurableSet_Iio).inter
    ((h n).inter (hf.inter ?_)))
  exact (P106.measurableSet_DW P.geo_meas (P.rawTime_meas _) (P.half_meas _)).compl

theorem valid_iff (n : ℕ) (x : X) : P.valid n x ↔
    (P100.Cuts (P.disk x) (P.geo x) (rationalPoint n) ∧
      n = firstProbe (bornRegion (P.disk x) (P.geo x) (rationalPoint n))) := by
  unfold valid P100.Cuts
  refine ⟨?_, ?_⟩
  · rintro ⟨hq, ht, hr, hn, hd⟩
    rw [P.region_eq hq x] at hr hn
    rw [← P.birth_eq hq x] at ht
    have hne : bornRegion (P.disk x) (P.geo x) (rationalPoint n) ≠
        targetComponent (P.disk x) (P.geo x) (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal := by
      intro he
      apply hd
      apply (P.target_iff hq x _).1
      change _ ∈ targetComponent _ _ (P.birth (rationalPoint n) x).toNNReal
      rw [← P.birth_eq hq x, ← he]
      exact hr
    exact ⟨⟨hq, ht, hr, hne⟩, (P106.probe_iff hr).2 hn⟩
  · rintro ⟨⟨hq, ht, hr, hne⟩, hn⟩
    refine ⟨hq, ?_, ?_, ?_, ?_⟩
    · rwa [← P.birth_eq hq x]
    · rwa [P.region_eq hq x]
    · rw [P.region_eq hq x]; exact (P106.probe_iff hr).1 hn
    · intro hd
      apply hne
      apply P112.comp_eq ⟨_, connectedComponentIn_subset _ _ hr, rfl⟩
        (P112.target_spec (P.marks x) (P.gen x).tame _).1 hr
      have htgt := (P.target_iff hq x _).2 hd
      simpa only [rawTime, ← P.birth_eq hq x] using htgt

end RawSamples
end CriticalFK.P474
