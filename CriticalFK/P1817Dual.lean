import CriticalFK.P1817Conf
import CriticalFK.P705Match
import CriticalFK.P659ReadCode

/-! P1817: the dual of a finite map with its marks and its marked flag. It keeps the source law of the finite maps. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1817
open ST1 I01

section Classes
variable {n : ℕ+}

def dualClass (c : ST1.F n) : ST1.F n := Quotient.mk (mapSetoid n) (P72.dualMap (representative c))

theorem dual_isom {x y : Decorated n} (h : Isom (P72.dualMap x) (P72.dualMap y)) : Isom x y := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  refine ⟨p, h1, h2, fun d => ?_, fun d => ?_⟩
  · have h5 := h3 (edgeFlip n (x.1.val d))
    change p (faceRotation x.1.val _) = faceRotation y.1.val _ at h5
    rw [P72.face_apply, P72.flip_flip, Equiv.symm_apply_apply, P72.face_apply, h2, P72.flip_flip, Equiv.eq_symm_apply] at h5
    exact h5.symm
  · have h5 := h4 d
    change d.1 ∈ x.2ᶜ ↔ _ ∈ y.2ᶜ at h5
    simpa [not_iff_not] using h5

theorem dualClass_injective : Function.Injective (dualClass (n := n)) := by
  intro c d h
  have h1 := dual_isom (Quotient.exact h)
  exact (Quotient.out_eq c).symm.trans ((Quotient.sound h1).trans (Quotient.out_eq d))

def classes (n : ℕ+) : ST1.F n ≃ ST1.F n :=
  Equiv.ofBijective dualClass (Finite.injective_iff_bijective.1 dualClass_injective)

theorem mirror_exists (c : ST1.F n) : Nonempty (Mirror (representative c) (representative (dualClass c))) :=
  (mirror_dual _).some.relabel (Quotient.exact (Quotient.out_eq (dualClass c)).symm)

def mirror (c : ST1.F n) : Mirror (representative c) (representative (dualClass c)) := (mirror_exists c).some

theorem weight_dual (c : ST1.F n) : FiniteModel.classWeight (dualClass c) = FiniteModel.classWeight c := by
  obtain ⟨p, h1, h2, h3, h4⟩ : Isom (P72.dualMap (representative c)) (representative (dualClass c)) :=
    Quotient.exact (Quotient.out_eq (dualClass c)).symm
  unfold FiniteModel.classWeight weight
  rw [← P72.ell_dual (representative c)]
  congr 1
  exact (P72.ell_iso ⟨p, h1, h2⟩ _ _ _ _ h3 h4).symm

theorem Mirror.marks_measurable {x y : Decorated n} (m : Mirror x y) : Measurable m.marks :=
  Measurable.subtype_mk (Measurable.of_eval fun i =>
    m.conf.continuous.measurable.comp ((Measurable.eval (a := i) measurable_id).comp measurable_subtype_coe))

/-- The marks are area marks in the dual map, too. -/
theorem Mirror.marks_law {x y : Decorated n} (m : Mirror x y) : (markMeasure x.1.val).map m.marks = markMeasure y.1.val := by
  have he : MeasurableEmbedding (Subtype.val : MarkTriple y.1.val → Fin 3 → FlagSphere y.1.val) :=
    MeasurableEmbedding.subtype_coe (P191.markTriple_measurableSet _)
  have := (P266.FiniteMeasureFacts_holds.1 n x.1).1
  have := (P266.FiniteMeasureFacts_holds.1 n y.1).1
  have hm := m.conf.continuous.measurable
  have h : ((markMeasure x.1.val).map m.marks).map Subtype.val = (markMeasure y.1.val).map Subtype.val := by
    rw [Measure.map_map he.measurable m.marks_measurable, P266.markMeasure_map, markProduct, ← m.area,
      ← Measure.pi_map_pi (fun _ => hm.aemeasurable)]
    have hc : Measurable fun p : Fin 3 → FlagSphere x.1.val => fun i => m.conf (p i) :=
      Measurable.of_eval fun i => hm.comp (Measurable.eval (a := i) measurable_id)
    change _ = Measure.map (fun p : Fin 3 → FlagSphere x.1.val => fun i => m.conf (p i)) (markProduct x.1.val)
    rw [← P266.markMeasure_map, Measure.map_map hc measurable_subtype_coe]
    rfl
  rw [← he.comap_map ((markMeasure x.1.val).map m.marks), h, he.comap_map]

def dualSample (s : ST1.Sample n) : ST1.Sample n := ⟨dualClass s.1, (mirror s.1).marks s.2⟩

theorem dualSample_measurable : Measurable (dualSample (n := n)) :=
  P191.measurable_sigma_out _ fun c => (P191.measurable_sigma_in (dualClass c)).comp (mirror c).marks_measurable

theorem sample_dual {G : ST1.Sample n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ s, G (dualSample s) ∂(ST1.sampleMeasure n) = ∫⁻ s, G s ∂(ST1.sampleMeasure n) := by
  have key : ∀ F : ST1.Sample n → ℝ≥0∞, Measurable F → ∫⁻ s, F s ∂(ST1.sampleMeasure n) =
      ∑ c : ST1.F n, ((FiniteModel.classWeight c : ℝ≥0∞) / FiniteModel.partitionFunction n) *
        ∫⁻ p, F ⟨c, p⟩ ∂markMeasure (representative c).1.val := by
    intro F hF
    unfold ST1.sampleMeasure
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lintegral_smul_measure, lintegral_map hF (P191.measurable_sigma_in c), smul_eq_mul]
  rw [key (fun s => G (dualSample s)) (hG.comp dualSample_measurable), key _ hG]
  refine Eq.trans ?_ (Equiv.sum_comp (classes n) _)
  refine Finset.sum_congr rfl fun c _ => ?_
  change _ = ((FiniteModel.classWeight (dualClass c) : ℝ≥0∞) / _) * ∫⁻ p, G ⟨dualClass c, p⟩ ∂markMeasure (representative (dualClass c)).1.val
  rw [weight_dual, ← (mirror c).marks_law, lintegral_map (f := fun p => G ⟨dualClass c, p⟩) (hG.comp (P191.measurable_sigma_in _)) (mirror c).marks_measurable]
  rfl

/-- The flag of the dual map: the neighbour across the side vf, so that the bit stays. -/
def dualFlagOf (c : ST1.F n) : ST1.Flag n ≃ ST1.Flag n :=
  (P70.across_involutive (representative c).1.val 1).toPerm.trans (mirror c).Q

theorem dualFlagOf_apply (c : ST1.F n) (t : ST1.Flag n) :
    dualFlagOf c t = (mirror c).Q (across (representative c).1.val 1 t) := rfl

end Classes

/-- The dual of a finite sample. -/
def dual (z : PalmSample) : PalmSample := ⟨z.1, ((dualSample z.2.1.1, z.2.1.2), dualFlagOf z.2.1.1.1 z.2.2)⟩

theorem dual_measurable : Measurable dual := by
  refine P191.measurable_sigma_out _ fun k => measurable_from_prod_countable_left fun t => ?_
  refine (P191.measurable_sigma_in (E := fun k => I01.FiniteSample k × ST1.Flag (ST4.size k)) k).comp ?_
  refine ((dualSample_measurable.comp measurable_fst).prodMk measurable_snd).prodMk ?_
  exact (measurable_of_countable fun c => dualFlagOf c t).comp ((P659.sample_class_measurable _).comp measurable_fst)

/-- **The source law is invariant.** -/
theorem source_dual {G : PalmSample → ℝ≥0∞} (hG : Measurable G) : ∫⁻ z, G (dual z) ∂palmSource = ∫⁻ z, G z ∂palmSource := by
  have hk : ∀ k, Measurable fun z : I01.FiniteSample k × ST1.Flag (ST4.size k) => (⟨k, z⟩ : PalmSample) := fun k =>
    P191.measurable_sigma_in (E := fun k => I01.FiniteSample k × ST1.Flag (ST4.size k)) k
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  have key : ∀ F : PalmSample → ℝ≥0∞, Measurable F → ∫⁻ z, F z ∂palmSource = ∑' k, ∫⁻ s, ∫⁻ u, ∑ t, F ⟨k, ((s, u), t)⟩
      ∂seedsLaw ∂(ST1.sampleMeasure (ST4.size k)) := by
    intro F hF
    rw [palmSource, lintegral_sum_measure]
    refine tsum_congr fun k => ?_
    have : SFinite (I01.finiteLaw k) := by unfold I01.finiteLaw; infer_instance
    have hF' : Measurable fun z : I01.FiniteSample k × ST1.Flag (ST4.size k) => F ⟨k, z⟩ := hF.comp (hk k)
    rw [lintegral_map hF (hk k), lintegral_prod _ hF'.aemeasurable]
    have e : ∀ y : I01.FiniteSample k, ∫⁻ t, F ⟨k, (y, t)⟩ ∂Measure.count = ∑ t, F ⟨k, (y, t)⟩ := fun y => by
      rw [lintegral_count, tsum_fintype]
    simp_rw [e]
    rw [I01.finiteLaw, lintegral_prod]
    exact (Finset.measurable_sum _ fun t _ => hF'.comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [key (fun z => G (dual z)) (hG.comp dual_measurable), key _ hG]
  refine tsum_congr fun k => ?_
  have hm : Measurable fun s : ST1.Sample (ST4.size k) => ∫⁻ u, ∑ t, G ⟨k, ((s, u), t)⟩ ∂seedsLaw := by
    refine Measurable.lintegral_prod_right' (f := fun y : ST1.Sample (ST4.size k) × Seeds => ∑ t, G ⟨k, (y, t)⟩) ?_
    exact Finset.measurable_sum _ fun t _ => (hG.comp (hk k)).comp (measurable_id.prodMk measurable_const)
  rw [← sample_dual hm]
  refine lintegral_congr fun s => lintegral_congr fun u => ?_
  exact Equiv.sum_comp (dualFlagOf s.1) fun t => G ⟨k, ((dualSample s, u), t)⟩

/-! What the dual sample shows. -/

theorem dual_loop (z : PalmSample) : (markedLoop (dual z)).loop = (mirror z.2.1.1.1).loops (markedLoop z).loop := by
  exact ((mirror z.2.1.1.1).loops_mk (across _ 1 z.2.2)).symm.trans
    (congrArg (mirror z.2.1.1.1).loops (P84.comp_one (representative z.2.1.1.1) z.2.2))

theorem dual_blue (z : PalmSample) : palmBlue (dual z) = palmRed z :=
  (congrArg (S03.bluePerimeter _) (dual_loop z)).trans ((mirror z.2.1.1.1).blue _)

theorem dual_red (z : PalmSample) : palmRed (dual z) = palmBlue z :=
  (congrArg (S03.redPerimeter _) (dual_loop z)).trans ((mirror z.2.1.1.1).red _)

theorem dual_bit (z : PalmSample) : (dual z).2.2.2 = z.2.2.2 := by
  change ((mirror z.2.1.1.1).Q (across _ 1 z.2.2)).2 = _
  rw [(mirror z.2.1.1.1).bit, P70.across_bit, Bool.not_not]

end CriticalFK.P1817
