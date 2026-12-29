import CriticalFK.P1341Sound
import CriticalFK.P1374Base
import CriticalFK.P1291Firm
import CriticalFK.P1311Marks
import CriticalFK.P1179Marks
import CriticalFK.P872Ring

/-! P1341: what is used of almost every sample of a marked extraction with its marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open S48 I01 S07 S08 P1153 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem sound_node (h : ∀ A, Sound (p.limit ω).tree A) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) :
    P1160.Good ((p.limit ω).perimeter [], (life v, v.2.2.2.2.2.1, path v)) ∧
      Firmly (life v, v.2.2.2.2.2.1, path v) := by
  have h1 := h a
  unfold Sound at h1
  rw [hv, ← perimeter_start] at h1
  exact h1

theorem held_of_firmly {e : Part} (h : Firmly e) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < e.1) :
    ∃ δ > 0, P1291.Held e.2.2 t δ := by
  obtain ⟨s, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have h1 : t < s := ENNReal.coe_lt_coe.1 h1
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (NNReal.coe_lt_coe.2 h1))
  obtain ⟨n, hn⟩ := h m
  refine ⟨1 / (n + 1 : ℝ), by positivity, fun q hq a => hn q (lt_trans (ENNReal.coe_lt_coe.2 ?_) h2) a⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  have : (q : ℝ) ≤ t := NNReal.coe_le_coe.2 hq
  linarith

/-- What is used at one sample. -/
structure Tame (p : PrimaryData Ω) (ω : Ω) : Prop where
  base : P1374.Base p ω
  held : ∀ a v, (p.limit ω).tree a = .inr v → ∀ t : ℝ≥0, (t : ℝ≥0∞) < life v →
    ∃ δ > 0, P1291.Held (path v) t δ
  dense : ∀ a v, (p.limit ω).tree a = .inr v → ∀ u τ : ℝ≥0, u < τ → (τ : ℝ) ≤ (life v).toReal →
    ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0

theorem tame_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, Tame p ω := by
  have hreq : PrimaryRequests p := hp.1.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [sound_ae h1 h3 hp, P872.labels_of_marked hp, P872.mesh_of_marked hp, hreq,
    P872.finite_ae hp.1 P872.palm_ae, hp.1.2.2.1.2.2.1] with ω k1 k2 k3 k4 k5 k6
  have hn := fun a => (k2 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := k6
  refine ⟨⟨hp.1.1, hn, k3.2.2.2.1, fun a v hv => (sound_node k1 hv).1.life_top, hL,
    P872.blue_limit hp.1.1 (fun j => (k5 j).1) hr (hn []), requested hn k4,
    fun a v hv => (sound_node k1 hv).1.free⟩, fun a v hv t ht => held_of_firmly (sound_node k1 hv).2 ht,
    fun a v hv u τ h1 h2 => (sound_node k1 hv).1.jumps h1 h2⟩

/-- No neutral time is a jump of a limit route. -/
def Neat (p : PrimaryData Ω) (z : Ω × MosaicMarks) : Prop :=
  ∀ a v, (p.limit z.1).tree a = .inr v → ∀ lo hi k, lo < hi →
    G (path v) (mosaicTime z.2 (.mark lo hi k)).toNNReal = 0

theorem jumps_countable (w : S12.SidePath) : {τ : ℝ≥0 | G w τ ≠ 0}.Countable := by
  have : {τ : ℝ≥0 | G w τ ≠ 0} ⊆ ⋃ n : ℕ, {τ | τ ≤ n ∧ (1 / (n + 1 : ℝ)) ≤ |G w τ|} := by
    intro τ hτ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hτ)
    obtain ⟨m, hm⟩ := exists_nat_ge τ
    refine mem_iUnion.2 ⟨max n m, hm.trans (by exact_mod_cast le_max_right _ _), le_trans ?_ hn.le⟩
    have : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left _ _
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (countable_iUnion fun n : ℕ => (finite_big w n (by positivity)).countable).mono this

theorem neat_ae (hp : IsMarkedPrimaryExtraction p) [SFinite p.law] :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Neat p z := by
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mt : Measurable fun ω => (p.limit ω).tree := hp.1.2.2.1.2.1
  have key : ∀ (a : S12.Address) (lo hi : ℚ) (k : ℕ), lo < hi → ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
      G (path (P661.nodePart ((p.limit z.1).tree a))) (mosaicTime z.2 (.mark lo hi k)).toNNReal = 0 := by
    intro a lo hi k hlt
    have m1 : Measurable fun z : Ω × MosaicMarks =>
        G (path (P661.nodePart ((p.limit z.1).tree a))) (mosaicTime z.2 (.mark lo hi k)).toNNReal :=
      P1311.G_measurable.comp (((P661.path_measurable.comp (P661.nodePart_continuous.measurable.comp
        ((measurable_pi_apply a).comp mt))).comp measurable_fst).prodMk
          ((P1311.time_measurable lo hi k).comp measurable_snd).real_toNNReal)
    rw [ae_iff]
    refine (Measure.measure_prod_null (m1 (measurableSet_singleton 0)).compl).2 (.of_forall fun ω => ?_)
    have hS := (jumps_countable (path (P661.nodePart ((p.limit ω).tree a)))).image (fun τ : ℝ≥0 => (τ : ℝ))
    refine measure_mono_null (fun m hm => ?_) (ae_iff.1 (P1179.marks_avoid_countable hS))
    intro h
    refine (h lo hi k hlt).2.2 ⟨_, hm, Real.coe_toNNReal _ ?_⟩
    by_contra hneg
    refine hm ?_
    change G _ _ = 0
    rw [Real.toNNReal_of_nonpos (not_le.1 hneg).le, G_zero]
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k =>
    ae_all_iff.2 fun h => key a lo hi k h] with z hz a v hv lo hi k h
  have := hz a lo hi k h
  rw [hv] at this
  exact this

end CriticalFK.P1341
