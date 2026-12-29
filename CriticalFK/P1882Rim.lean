import CriticalFK.P1882Own
import CriticalFK.P1882Entry

/-! P1882: the labels of the entry itself: positive, at most one, infinitely many below one; and the disk has positive perimeter.
The labels are read from the windows of `P1882Entry`, the perimeter from the certificate `P1878.Gap1_of` for the address []. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1882
open I01 S48 P559 P1825 P1294

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- The perimeter and the labels of an entry. -/
def reading {k : ℕ} (x : FiniteSample k) (P : ℝ) (d : FanCaller (ST1.representative x.1.1)) : ℝ × Labels :=
  ((d.disk.filling.1 : ℝ) / P, fun l => place d.disk.filling.1 ((d.targetAt x l).map (d.disk.boundary.idxOf ·)))

/-- A closed condition on perimeter and labels, true from some size on, holds for the limit records. -/
theorem pass_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsBlockExtraction p F L) {c : FiniteChartCode}
    (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) {D : ℕ → Set (ℝ × Labels)} (hD : ∀ n, IsClosed (D n)) (mono : Monotone D)
    (h : ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound, ∃ n, ∀ᶠ j in atTop, ∀ d, P1295.finiteEntry p c b j i z = some d → d.fresh = false →
      reading (p.finite j z.1).2.1 (p.scale j) d ∈ D n) :
    ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false →
      ∃ n, (P1785.per (localInput c b x).1 i, ((localInput c b x).2 i).2.2.1) ∈ D n := by
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  let C : ℕ → Set (BlockJoint c) := fun n => {x | (x.2.2.2.1 (some b) i).1 = true} ∪
    {x | (P1785.per (x.2.1 b).2 i, (x.2.2.2.1 (some b) i).2.2.1) ∈ D n}
  have hC : ∀ n, IsClosed (C n) := fun n => by
    refine IsClosed.union ?_ ((hD n).preimage ?_)
    · have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
      exact (isClosed_discrete {true}).preimage h
    · refine Continuous.prodMk (by unfold P1785.per; fun_prop) ?_
      exact (by fun_prop : Continuous fun e : EntryMode => e.2.2.1).comp (by fun_prop)
  have key := P1785.closed_limit hp hm hC (fun n n' hn x hx => hx.imp_right fun h => mono hn h) fun bound => by
    filter_upwards [h bound, P1785.fine_ae h1 h3 hp.1 c bound] with z ⟨n, hn⟩ hz
    refine ⟨n, ?_⟩
    filter_upwards [hn, hz.real] with j hn hr
    cases hmode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 with
    | true => exact .inl hmode
    | false =>
      right
      obtain ⟨d, hd, hf, -, e1, e2, -⟩ := entry_reads F (hz.bit j) hr hmode
      have h4 := hn d hd hf
      rw [mem_ofPred_eq, e1, show ((finiteJointAt p F c j z).2.2.2.1 (some b) i).2.2.1 = _ from funext e2]
      exact h4
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hS : MeasurableSet (⋃ n, C n) := .iUnion fun n => (hC n).measurableSet
  have : ∀ᵐ x ∂limitChartJoint p L c bound, x ∈ ⋃ n, C n :=
    (ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable hS).2
      (((ae_allCharts p c _).1 key bound).mono fun z hz => mem_iUnion.2 hz)
  filter_upwards [this] with x hx hmode
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  refine ⟨n, hn.resolve_left fun h => ?_⟩
  have h : ((localInput c b x).2 i).1 = true := h
  rw [hmode] at h; cases h

/-- A condition on the perimeter and on one label which has a place. -/
def At (K : Set (ℝ × ℝ)) (m : ℕ) : Set (ℝ × Labels) := (fun w : ℝ × Labels => (w.1, w.2 m)) ⁻¹' (Prod.map id Sum.inr '' K)

theorem isClosed_at {K : Set (ℝ × ℝ)} (hK : IsClosed K) (m : ℕ) : IsClosed (At K m) :=
  ((IsClosedEmbedding.id.prodMap IsClosedEmbedding.inr).isClosedMap _ hK).preimage (by fun_prop)

theorem mem_at {K : Set (ℝ × ℝ)} {m : ℕ} {w : ℝ × Labels} : w ∈ At K m ↔ ∃ y, w.2 m = .inr y ∧ (w.1, y) ∈ K := by
  constructor
  · rintro ⟨⟨r, y⟩, h, e⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact ⟨y, e2.symm, (show r = w.1 from e1) ▸ h⟩
  · rintro ⟨y, e, h⟩
    exact ⟨(w.1, y), h, Prod.ext rfl e.symm⟩

/-- The place is away from 0, at most 1. -/
def Low (n : ℕ) : Set (ℝ × ℝ) := {q | 1 / ((n : ℝ) + 1) ≤ q.2 * q.1 ∧ q.2 ≤ 1}
/-- The place is away from 1. -/
def High (n : ℕ) : Set (ℝ × ℝ) := {q | 1 / ((n : ℝ) + 1) ≤ (1 - q.2) * q.1}

theorem isClosed_low (n : ℕ) : IsClosed (Low n) :=
  IsClosed.inter (isClosed_le continuous_const (by fun_prop) : IsClosed {q : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ q.2 * q.1})
    (isClosed_le (by fun_prop) continuous_const : IsClosed {q : ℝ × ℝ | q.2 ≤ 1})
theorem isClosed_high (n : ℕ) : IsClosed (High n) := isClosed_le continuous_const (by fun_prop)

theorem step_mono {n n' : ℕ} (h : n ≤ n') : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  gcongr

theorem low_mono {n n' : ℕ} (h : n ≤ n') : Low n ⊆ Low n' := fun _ hq => ⟨(step_mono h).trans hq.1, hq.2⟩
theorem high_mono {n n' : ℕ} (h : n ≤ n') : High n ⊆ High n' := fun _ hq => (step_mono h).trans hq

theorem at_mono {K K' : Set (ℝ × ℝ)} (h : K ⊆ K') (m : ℕ) : At K m ⊆ At K' m := preimage_mono (image_mono h)

/-- **The entries of a block at almost every sample.** -/
theorem finite_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p) {c : FiniteChartCode}
    (hc : c.Separable) (b : Fin c.blocks) (i bound : ℕ) : ∀ᵐ z ∂limitChartMeasure p c bound,
      (∃ n : ℕ, ∀ᶠ j in atTop, ∀ d, P1295.finiteEntry p c b j i z = some d → d.fresh = false → 1 / ((n : ℝ) + 1) ≤ (d.disk.filling.1 : ℝ) / p.scale j) ∧
      Trim p z.1 (Olds fun j d => P1295.finiteEntry p c b j i z = some d) := by
  filter_upwards [P1785.fine_ae h1 h3 hp c bound, ae_restrict_of_ae (P1665.ends_ae h1 h3 hp),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1341.tame_ae h1 h3 hp)),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1291.limit_nodes h1 h3 hp)),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1879.neat_ae h1 h3 hp)),
    P1878.Gap1_of h1 h3 Ω p hp c hc b i bound [] 1 one_pos] with z g hE hT hU hN ⟨θ, _, _, _, κ, k, K, a1⟩
  constructor
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt k
    refine ⟨n, ?_⟩
    filter_upwards [a1, g.good.scale.eventually_gt_atTop 0] with j a1 hP d hd hf
    have h5 : Firm (p.finite j z.1).2.1 (p.scale j) κ θ K d d := a1 d hd hf
    have h6 := h5.size
    rw [le_div_iff₀ hP]
    have := mul_le_mul_of_nonneg_right hn.le hP.le
    linarith
  · exact block_trim ⟨g.bit, g.good, g.dense, g.neutral, g.typ, hT.held, hE⟩ ⟨g.typ, hN, hU.1, g.good⟩ g.real b i

/-- **The labels of the entry.** -/
theorem rim_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsBlockExtraction p F L) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false → 0 < P1785.per (localInput c b x).1 i ∧
      (∀ m, ∃ y, ((localInput c b x).2 i).2.2.1 m = .inr y ∧ 0 < y ∧ y ≤ 1) ∧
      ∀ n, ∃ m ≥ n, ∃ y, ((localInput c b x).2 i).2.2.1 m = .inr y ∧ y < 1 := by
  have fin := finite_ae h1 h3 hp.1 hc b i
  -- one label on the rim
  have value : ∀ {j : ℕ} {z : Ω × MosaicMarks} {d : FanCaller (ST1.representative (p.finite j z.1).2.1.1.1)} {m u n : ℕ}, 0 < p.scale j →
      d.targetAt (p.finite j z.1).2.1 m = some u → u ∈ d.disk.boundary → P1879.Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary u →
      reading (p.finite j z.1).2.1 (p.scale j) d ∈ At (Low n) m ∧ reading (p.finite j z.1).2.1 (p.scale j) d ∈ At (High n) m := by
    intro j z d m u n hP hu hb W
    have hq := List.idxOf_lt_length_iff.2 hb
    have hlo := W.lo
    have hhi := W.hi
    rw [P656.boundary_length] at hq hhi
    have hp' : (0 : ℝ) < d.disk.filling.1 := by exact_mod_cast (by omega : 0 < d.disk.filling.1)
    have hq' : (d.disk.boundary.idxOf u : ℝ) ≤ d.disk.filling.1 := by exact_mod_cast hq.le
    have e : (reading (p.finite j z.1).2.1 (p.scale j) d).2 m = .inr ((d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1) := by simp [reading, hu, place]
    refine ⟨mem_at.2 ⟨_, e, ?_, (div_le_one hp').2 hq'⟩, mem_at.2 ⟨_, e, ?_⟩⟩
    · show 1 / ((n : ℝ) + 1) ≤ (d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1 * ((d.disk.filling.1 : ℝ) / p.scale j)
      rw [div_mul_div_cancel₀ hp'.ne', le_div_iff₀ hP, one_div_mul_eq_div]; exact hlo
    · show 1 / ((n : ℝ) + 1) ≤ (1 - (d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1) * ((d.disk.filling.1 : ℝ) / p.scale j)
      rw [show (1 - (d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1) * ((d.disk.filling.1 : ℝ) / p.scale j) =
        ((d.disk.filling.1 : ℝ) - d.disk.boundary.idxOf u) / p.scale j by field_simp, le_div_iff₀ hP, one_div_mul_eq_div]
      linarith
  have c1 := pass_ae h1 h3 hp hc b i (D := fun n => {w | 1 / ((n : ℝ) + 1) ≤ w.1}) (fun n => isClosed_le continuous_const continuous_fst)
    (fun n n' hn w hw => (step_mono hn).trans hw) fun bound => (fin bound).mono fun z hz => hz.1
  have c2 : ∀ m, _ := fun m => pass_ae h1 h3 hp hc b i (D := fun n => At (Low n) m) (fun n => isClosed_at (isClosed_low n) m)
    (fun n n' hn => at_mono (low_mono hn) m)
    fun bound => (fin bound).mono fun z ⟨⟨n₀, h0⟩, hT⟩ => by
      obtain ⟨n₁, h4⟩ := hT.wide m
      obtain ⟨N, h5⟩ := hT.many 1
      refine ⟨max n₀ n₁, ?_⟩
      filter_upwards [h0, h4, h5, hp.1.1.1.eventually_gt_atTop 0] with j h0 h4 h5 hP d hd hf
      have hrim : d.originalRim ≠ [] := by
        obtain ⟨l, hl⟩ := Finset.card_pos.1 (h5 d ⟨hf, hd⟩)
        obtain ⟨-, u, hu, -⟩ := Finset.mem_filter.1 hl
        exact List.ne_nil_of_mem (P964.rim_of_target hu)
      obtain ⟨u, hu, -⟩ := P1697.all_targets (x := p.finite j z.1) hrim m
      by_cases hb : u ∈ d.disk.boundary
      · exact at_mono (low_mono (le_max_right n₀ n₁)) m (value hP hu hb (h4 d ⟨hf, hd⟩ u hu hb)).1
      · have h6 := h0 d hd hf
        have h7 : (d.disk.filling.1 : ℝ) ≠ 0 := by
          intro h
          rw [h, zero_div] at h6
          exact absurd h6 (not_le.2 (by positivity))
        refine mem_at.2 ⟨1, ?_, ?_, le_rfl⟩
        · simp [reading, hu, place, List.idxOf_eq_length hb, P656.boundary_length, div_self h7]
        · show _ ≤ 1 * ((d.disk.filling.1 : ℝ) / p.scale j)
          rw [one_mul]
          exact (step_mono (le_max_left n₀ n₁)).trans h6
  have c3 : ∀ m, _ := fun m => pass_ae h1 h3 hp hc b i (D := fun n => ⋃ l ∈ Finset.Icc m (m + n), At (High n) l)
    (fun n => Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun l _ => isClosed_at (isClosed_high n) l)
    (fun n n' hn => iUnion₂_subset fun l hl => (at_mono (high_mono hn) l).trans
      (subset_iUnion₂_of_subset l (Finset.Icc_subset_Icc_right (by omega) hl) Subset.rfl))
    fun bound => (fin bound).mono fun z ⟨_, hT⟩ => by
      obtain ⟨N, h5⟩ := hT.many (m + 1)
      choose n hn using hT.wide
      refine ⟨max N ((Finset.range N).sup n), ?_⟩
      filter_upwards [h5, (Finset.eventually_all (Finset.range N)).2 fun l _ => hn l, hp.1.1.1.eventually_gt_atTop 0] with j h5 hn hP d hd hf
      obtain ⟨l, h6, h7⟩ : ∃ l ∈ ((Finset.range N).filter fun m => ∃ s, d.targetAt (p.finite j z.1).2.1 m = some s ∧ s ∈ d.disk.boundary), m ≤ l := by
        by_contra hno
        push Not at hno
        have h8 := (h5 d ⟨hf, hd⟩).trans (Finset.card_le_card fun l hl => Finset.mem_range.2 (hno l hl))
        rw [Finset.card_range] at h8; omega
      obtain ⟨h8, u, hu, hb⟩ := Finset.mem_filter.1 h6
      have h9 := Finset.mem_range.1 h8
      refine mem_iUnion₂.2 ⟨l, Finset.mem_Icc.2 ⟨h7, by have := le_max_left N ((Finset.range N).sup n); omega⟩, ?_⟩
      exact at_mono (high_mono ((Finset.le_sup (f := n) h8).trans (le_max_right _ _))) l
        (value hP hu hb (hn l h8 d ⟨hf, hd⟩ u hu hb)).2
  filter_upwards [c1, ae_all_iff.2 c2, ae_all_iff.2 c3] with x a1 a2 a3 hm
  have hper : 0 < P1785.per (localInput c b x).1 i := by
    obtain ⟨n, hn⟩ := a1 hm
    exact lt_of_lt_of_le (by positivity) hn
  refine ⟨hper, fun m => ?_, fun m => ?_⟩
  · obtain ⟨n, hn⟩ := a2 m hm
    obtain ⟨y, hy, y1, y2⟩ := mem_at.1 hn
    refine ⟨y, hy, ?_, y2⟩
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) y1) hper.le
  · obtain ⟨n, hn⟩ := a3 m hm
    obtain ⟨l, hl, hn⟩ := mem_iUnion₂.1 hn
    obtain ⟨y, hy, y1⟩ := mem_at.1 hn
    refine ⟨l, (Finset.mem_Icc.1 hl).1, y, hy, ?_⟩
    have := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) y1) hper.le
    linarith

end CriticalFK.P1882
