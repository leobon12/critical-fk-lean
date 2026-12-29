import CriticalFK.P1048Codes
import CriticalFK.P1048Tests
import CriticalFK.P1048Push
import CriticalFK.P992

/-! P1048, part 5: welding of two half-disk codes along a loop is a Borel relation. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P1048
open P721 S49 ST3

theorem measurable_halfGood : MeasurableSet halfGood := by
  let ι : C(points hd, Dc) := ⟨fun z => ⟨z.val, hd_Dc z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have h1 : IsClosed {f : HalfCode | DifferentiableOn ℂ (side f) (points hd)} := by
    convert (Pf.S23_T1.isClosed_differentiable hd.isOpen).preimage
      (ContinuousMap.continuous_precomp ι : Continuous fun f : HalfCode => f.comp ι) using 1
    ext f
    refine (differentiableOn_congr fun z hz => ?_).symm
    exact (Pf.S23_T1.ext_coe (f.comp ι) ⟨z, hz⟩).trans (side_coe f (ι ⟨z, hz⟩)).symm
  have h2 : MeasurableSet {f : HalfCode | Function.Injective f} := by
    have hc (n : ℕ) : IsClosed {f : HalfCode | ∃ q ∈ {q : Dc × Dc | 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2},
        (q, f) ∈ {p : (Dc × Dc) × HalfCode | p.2 p.1.1 = p.2 p.1.2}} :=
      Pf.S23_T1.isClosed_exists_mem (isClosed_le continuous_const continuous_dist).isCompact
        (isClosed_eq (continuous_eval.comp (continuous_snd.prodMk continuous_fst.fst))
          (continuous_eval.comp (continuous_snd.prodMk continuous_fst.snd)))
    convert (MeasurableSet.iUnion fun n => (hc n).measurableSet).compl using 1
    ext f
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro h n ⟨⟨v, w⟩, hd, hvw⟩
      have he : v = w := h hvw
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change _ ≤ dist v w at hd
      rw [he, dist_self] at hd
      exact hd.not_gt hp
    · intro h v w hvw
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h n ⟨(v, w), hn.le, hvw⟩
  have h3 : IsOpen {f : HalfCode | MapsTo (side f) Dc (ring 0)} := by
    have h4 : IsOpen {f : HalfCode | MapsTo f univ (ring 0)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (P615.isOpen_ring 0)
    convert h4 using 1
    ext f
    change MapsTo (side f) Dc (ring 0) ↔ MapsTo f univ (ring 0)
    exact ⟨fun h z _ => side_coe f z ▸ h z.property,
      fun h z hz => by rw [side_coe f ⟨z, hz⟩]; exact h (mem_univ _)⟩
  exact h1.measurableSet.inter (h2.inter h3.measurableSet)

/-- Borel conditions on loops may be tested on parametrized loops. -/
theorem descend {S : Set (Loop × HalfCode)}
    (h : MeasurableSet {p : ParametrizedLoop × HalfCode | (loopOf p.1, p.2) ∈ S}) :
    MeasurableSet S := by
  let : PolishSpace Loop := loop_polish
  let q : ParametrizedLoop × HalfCode → Loop × HalfCode := fun p => (loopOf p.1, p.2)
  have mq : Measurable q := (loopOf_continuous.comp continuous_fst).measurable.prodMk measurable_snd
  have sq : Function.Surjective q := by
    rintro ⟨L, f⟩
    obtain ⟨η, rfl⟩ := (Quot.mk_surjective : Function.Surjective loopOf) L
    exact ⟨(η, f), rfl⟩
  exact (mq.measurableSet_preimage_iff_of_surjective sq).mp h

theorem measurable_miss {K : Set Dc} (hK : IsCompact K) :
    MeasurableSet {p : Loop × HalfCode | ∀ z ∈ K, pt (p.2 z) ∉ p.1.trace} := by
  apply descend
  have hc : IsClosed {p : ParametrizedLoop × HalfCode | ∃ a ∈ K ×ˢ (univ : Set LoopCircle),
      (a, p) ∈ {q : (Dc × LoopCircle) × (ParametrizedLoop × HalfCode) |
        q.2.1 q.1.2 = pt (q.2.2 q.1.1)}} := by
    refine Pf.S23_T1.isClosed_exists_mem (hK.prod isCompact_univ) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp (continuous_snd.fst.prodMk continuous_fst.snd)
    · exact OnePoint.continuous_coe.comp
        (continuous_eval.comp (continuous_snd.snd.prodMk continuous_fst.fst))
  convert hc.measurableSet.compl using 1
  ext ⟨η, f⟩
  simp only [mem_ofPred_eq, trace_loopOf, mem_compl_iff]
  constructor
  · rintro h ⟨⟨z, t⟩, ⟨hz, -⟩, he⟩
    exact h z hz ⟨t, he⟩
  · rintro h z hz ⟨t, he⟩
    exact h ⟨(z, t), ⟨hz, mem_univ _⟩, he⟩

def ev (t : Icc (-1 : ℝ) 1) : Dc := ⟨(t : ℝ), real_Dc t.property⟩
theorem cont_ev : Continuous ev :=
  (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
theorem side_ev (f : HalfCode) (t : Icc (-1 : ℝ) 1) : side f ((t : ℝ) : ℂ) = f (ev t) :=
  side_coe f (ev t)

theorem measurable_trace : MeasurableSet {p : Loop × HalfCode |
    ∀ t ∈ Icc (-1 : ℝ) 1, side p.2 t ∈ flat p.1.trace} := by
  apply descend
  have hc (t : Icc (-1 : ℝ) 1) : IsClosed {p : ParametrizedLoop × HalfCode |
      ∃ s, p.1 s = pt (p.2 (ev t))} :=
    P992.closed_exists_eq (F := fun p : LoopCircle × (ParametrizedLoop × HalfCode) => p.2.1 p.1)
      (G := fun p => pt (p.2 (ev t)))
      (continuous_eval.comp (continuous_snd.fst.prodMk continuous_fst))
      (OnePoint.continuous_coe.comp ((continuous_eval_const _).comp continuous_snd))
  convert (isClosed_iInter hc).measurableSet using 1
  ext ⟨η, f⟩
  simp only [mem_ofPred_eq, trace_loopOf, mem_iInter]
  constructor
  · intro h t
    have := h t t.property
    rw [side_ev] at this
    exact this
  · intro h t ht
    have := h ⟨t, ht⟩
    rw [← side_ev] at this
    exact this

theorem measurable_edges : MeasurableSet {p : HalfCode × HalfCode | Edges p.1 p.2} := by
  have e1 (t : Icc (-1 : ℝ) 1) : Continuous fun p : HalfCode × HalfCode => p.1 (ev t) :=
    (continuous_eval_const _).comp continuous_fst
  have e2 (t : Icc (-1 : ℝ) 1) : Continuous fun p : HalfCode × HalfCode => p.2 (ev t) :=
    (continuous_eval_const _).comp continuous_snd
  have j1 : Continuous fun p : Icc (-1 : ℝ) 1 × (HalfCode × HalfCode) => p.2.1 (ev p.1) :=
    continuous_eval.comp (continuous_snd.fst.prodMk (cont_ev.comp continuous_fst))
  have j2 : Continuous fun p : Icc (-1 : ℝ) 1 × (HalfCode × HalfCode) => p.2.2 (ev p.1) :=
    continuous_eval.comp (continuous_snd.snd.prodMk (cont_ev.comp continuous_fst))
  have c1 := isClosed_iInter fun s => P992.closed_exists_eq j2 (e1 s)
  have c2 := isClosed_iInter fun s => P992.closed_exists_eq j1 (e2 s)
  let l : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let r : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have c3 := ((isClosed_eq (e1 l) (e2 l)).inter (isClosed_eq (e1 r) (e2 r))).union
    ((isClosed_eq (e1 l) (e2 r)).inter (isClosed_eq (e1 r) (e2 l)))
  convert (c1.inter (c2.inter c3)).measurableSet using 1
  ext ⟨f, g⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, Edges, ← side_ev, Subtype.forall,
    Subtype.exists, exists_prop, l, r]

/-- The open half-disk is an increasing union of compact sets. -/
def core (n : ℕ) : Set Dc := {z | 1 / ((n : ℝ) + 1) ≤ (z : ℂ).im ∧ ‖(z : ℂ)‖ ≤ 1 - 1 / ((n : ℝ) + 1)}

theorem core_compact (n : ℕ) : IsCompact (core n) :=
  ((isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)).inter
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const)).isCompact

theorem core_hd {n : ℕ} {z : Dc} (hz : z ∈ core n) : (z : ℂ) ∈ points hd := by
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact mem_hd.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩

theorem exists_core {z : ℂ} (hz : z ∈ points hd) : ∃ n, (⟨z, hd_Dc hz⟩ : Dc) ∈ core n := by
  obtain ⟨h1, h2⟩ := mem_hd.1 hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h2 (sub_pos.2 h1))
  have h3 := hn.trans_le (min_le_left _ _)
  have h4 := hn.trans_le (min_le_right _ _)
  exact ⟨n, h3.le, show ‖z‖ ≤ _ by linarith⟩

theorem half_mem : Complex.I / 2 ∈ points hd := mem_hd.2 ⟨by simp; norm_num, by simp⟩

theorem hd_preconnected : IsPreconnected (points hd) := by
  have h : points hd = Metric.ball 0 1 ∩ {z : ℂ | 0 < z.im} := by
    ext z; rw [mem_hd]; exact and_congr_left' mem_ball_zero_iff.symm
  rw [h]
  exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- A connected image which misses the loop lies on one side. -/
theorem side_cases {L : Loop} {f : HalfCode} (hm : ∀ z ∈ points hd, pt (side f z) ∉ L.trace)
    {z w : ℂ} (hz : z ∈ points hd) (hw : w ∈ points hd) (h : pt (side f z) ∈ outer L) :
    pt (side f w) ∈ outer L := by
  have hc : IsPreconnected ((fun z => pt (side f z)) '' points hd) :=
    hd_preconnected.image _ (OnePoint.continuous_coe.comp_continuousOn ((side_cont f).mono hd_Dc))
  have h1 : (fun z => pt (side f z)) '' points hd ⊆ L.traceᶜ := by
    rintro _ ⟨z, hz, rfl⟩; exact hm z hz
  have h2 := hc.subset_connectedComponentIn (mem_image_of_mem _ hz) h1
  unfold outer at h ⊢
  rw [connectedComponentIn_eq h]
  exact h2 (mem_image_of_mem _ hw)

theorem miss_iff {L : Loop} {f : HalfCode} : (∀ n, ∀ z ∈ core n, pt (f z) ∉ L.trace) ↔
    ∀ z ∈ points hd, pt (side f z) ∉ L.trace := by
  constructor
  · intro h z hz
    obtain ⟨n, hn⟩ := exists_core hz
    rw [side_coe f ⟨z, hd_Dc hz⟩]
    exact h n _ hn
  · intro h n z hz
    rw [← side_coe]; exact h z (core_hd hz)

theorem measurable_base (S : Set (Loop × ST3.Sphere)) (hS : MeasurableSet S) :
    MeasurableSet {p : Loop × HalfCode | (p.1, pt (side p.2 (Complex.I / 2))) ∈ S} := by
  apply hS.preimage
  refine measurable_fst.prodMk (OnePoint.continuous_coe.measurable.comp ?_)
  exact side_joint.comp (measurable_snd.prodMk measurable_const)

theorem measurable_missAll : MeasurableSet {p : Loop × HalfCode |
    ∀ z ∈ points hd, pt (side p.2 z) ∉ p.1.trace} := by
  convert MeasurableSet.iInter fun n => measurable_miss (core_compact n) using 1
  ext p
  simp only [mem_iInter, mem_ofPred_eq]
  exact miss_iff.symm

theorem measurable_inner : MeasurableSet {p : Loop × HalfCode | p.2 ∈ halfGood ∧
    MapsTo (side p.2) (points hd) (inside p.1)} := by
  convert (measurable_halfGood.preimage measurable_snd).inter (measurable_missAll.inter
    (measurable_base _ P170.measurableSet_inner)) using 1
  ext ⟨L, f⟩
  refine and_congr_right fun hf => ⟨fun h => ⟨fun z hz ht => (h hz).1 (Or.inl ht), (h half_mem).1⟩, ?_⟩
  rintro ⟨hm, hb⟩ z hz
  refine ⟨?_, ?_⟩
  · rintro (ht | ho)
    · exact hm z hz ht
    · exact hb (Or.inr (side_cases hm hz half_mem ho))
  · rintro (h0 : side f z = 0)
    have h1 : 0 < ‖side f z‖ := (hf.2.2 (hd_Dc hz)).1
    rw [h0, norm_zero] at h1
    exact lt_irrefl _ h1

theorem measurable_outer : MeasurableSet {p : Loop × HalfCode | p.2 ∈ halfGood ∧
    MapsTo (side p.2) (points hd) (outside pWin p.1)} := by
  convert (measurable_halfGood.preimage measurable_snd).inter (measurable_missAll.inter
    (measurable_base _ P170.measurableSet_outer)) using 1
  ext ⟨L, f⟩
  refine and_congr_right fun hf => ⟨fun h => ⟨fun _ hz => connectedComponentIn_subset _ _ (h hz).2,
    (h half_mem).2⟩, ?_⟩
  rintro ⟨hm, hb⟩ z hz
  exact ⟨(P615.points_ringWin 0).symm ▸ hf.2.2 (hd_Dc hz), side_cases hm half_mem hz hb⟩

/-- The pulled field and its boundary length, jointly in the field and the code. -/
theorem measurable_pull : Measurable fun q : PField × halfGood => chg 2 hd (side q.2.val) q.1 :=
  S05M6.measurable_chg_family 2 (F := fun f : halfGood => side f.val) (fun f => side_conf f.property)
    fun _ _ => side_joint.comp (measurable_subtype_coe.prodMk measurable_const)

theorem measurable_len : Measurable fun q : PField × halfGood => len q.1 q.2.val :=
  P101.measurable_smul ((P88.measurable_boundaryCritical flat_hd).comp measurable_pull) _

theorem measurable_weld : MeasurableSet {q : (PField × Loop) × (halfGood × halfGood) |
    Weld q.1.1 q.1.2 q.2.1 q.2.2} := by
  have p1 : Measurable fun q : (PField × Loop) × (halfGood × halfGood) => (q.1.1, q.2.1) := by fun_prop
  have p2 : Measurable fun q : (PField × Loop) × (halfGood × halfGood) => (q.1.1, q.2.2) := by fun_prop
  have l1 : Measurable fun q : (PField × Loop) × (halfGood × halfGood) => (q.1.2, q.2.1.val) := by fun_prop
  have l2 : Measurable fun q : (PField × Loop) × (halfGood × halfGood) => (q.1.2, q.2.2.val) := by fun_prop
  have cc : Measurable fun q : (PField × Loop) × (halfGood × halfGood) => (q.2.1.val, q.2.2.val) := by
    fun_prop
  have sj (π : halfGood × halfGood → halfGood) (hπ : Measurable π) :
      Measurable fun p : ((PField × Loop) × (halfGood × halfGood)) × ℝ => side (π p.1.2).val (p.2 : ℂ) :=
    side_joint.comp ((measurable_subtype_coe.comp (hπ.comp measurable_fst.snd)).prodMk
      (Complex.measurable_ofReal.comp measurable_snd))
  have h1 := measurable_inner.preimage l1
  have h2 := measurable_outer.preimage l2
  have h3 := measurable_trace.preimage l1
  have h4 := measurable_edges.preimage cc
  have h5 := ((measurable_cg flat_hd).preimage measurable_pull).preimage p1
  have h6 := ((measurable_cg flat_hd).preimage measurable_pull).preimage p2
  have h7 := measurable_push_eq (f := fun q t => side q.2.1.val (t : ℝ))
    (g := fun q t => side q.2.2.val (t : ℝ)) (measurable_len.comp p1) (measurable_len.comp p2)
    (sj _ measurable_fst) (sj _ measurable_snd)
  convert h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7))))) using 1
  ext q
  exact ⟨fun H => ⟨⟨q.2.1.property, H.inner⟩, ⟨q.2.2.property, H.outer⟩, H.trace, H.edges, H.cgf, H.cgg,
    H.push⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a.2, b.2, c, d, e, f, g⟩⟩

/-- Membership in the arc of a code is a Borel relation. -/
theorem measurable_arc : MeasurableSet {p : HalfCode × ℂ | p.2 ∈ arc p.1} := by
  obtain ⟨K, hK, -, hKJ⟩ := P88.cpt_line flat_hd.1
  have hc (n : ℕ) : IsClosed {p : HalfCode × ℂ | ∃ t ∈ (Subtype.val ⁻¹' K n : Set (Icc (-1 : ℝ) 1)),
      (t, p) ∈ {q : Icc (-1 : ℝ) 1 × (HalfCode × ℂ) | q.2.1 (ev q.1) = q.2.2}} :=
    Pf.S23_T1.isClosed_exists_mem ((hK n).1.isClosed.preimage continuous_subtype_val).isCompact
      (isClosed_eq (continuous_eval.comp (continuous_snd.fst.prodMk (cont_ev.comp continuous_fst)))
        continuous_snd.snd)
  convert MeasurableSet.iUnion fun n => (hc n).measurableSet using 1
  ext ⟨f, z⟩
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hKJ.symm ▸ ht)
    exact ⟨n, ⟨t, Ioo_subset_Icc_self ht⟩, hn, (side_ev f _).symm.trans he⟩
  · rintro ⟨n, t, ht, he⟩
    exact ⟨t, (hK n).2 ht, (side_ev f t).trans he⟩

end CriticalFK.P1048

#print axioms CriticalFK.P1048.measurable_weld
#print axioms CriticalFK.P1048.measurable_arc
