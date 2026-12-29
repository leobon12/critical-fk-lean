import CriticalFK.P938Loops
import CriticalFK.P792

/-! P1051, 2: the loops outside a loop `L` in the disk, read through the inverted chart, are a Borel function (as `P938.Lp.loopsOf` for the inside). -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1051
open S49 ST3 P615 P938.Lp

local instance : PolishSpace Loop := loop_polish
local instance : PolishSpace LoopCollection := collection_polish

/-- Loops in the part of the disk outside `L`. -/
def beyond (L : Loop) : Set Loop := {M | M.trace ⊆ pt '' outside pWin L}

theorem beyond_iff {L M : Loop} : M ∈ beyond L ↔ M ∈ inRing ∧ M.trace ⊆ outer L := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨z, hz, rfl⟩ := h hx
    · exact ⟨z, by rw [← points_ringWin]; exact hz.1, rfl⟩
    · exact hz.2
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨z, hz, rfl⟩ := h1 hx
    exact ⟨z, ⟨by rw [points_ringWin]; exact hz, h2 hx⟩, rfl⟩

theorem isClosed_traces : IsClosed {x : Loop × Sph | x.2 ∈ x.1.trace} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨η, z⟩ hz
  have hc : η.traceᶜ ∈ 𝓝 z := (P170.trace_isClosed η).isOpen_compl.mem_nhds hz
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds hc
  have hm : Disjoint η.trace K := (disjoint_compl_right_iff_subset.2 subset_rfl).mono_right hKs
  filter_upwards [prod_mem_nhds ((P170.isOpen_miss hKc).mem_nhds hm) hK] with x hx hxt
  exact disjoint_left.1 hx.1 hxt hx.2

theorem measurableSet_beyond : MeasurableSet {q : Loop × Loop | q.2 ∈ beyond q.1} := by
  have h1 : IsClosed {x : (Loop × Loop) × Sph | x.2 ∈ x.1.2.trace ∧ x.2 ∉ outer x.1.1} := by
    have a1 : IsClosed {x : (Loop × Loop) × Sph | x.2 ∈ x.1.2.trace} :=
      isClosed_traces.preimage (f := fun x : (Loop × Loop) × Sph => (x.1.2, x.2)) (by fun_prop)
    have a2 : IsClosed {x : (Loop × Loop) × Sph | x.2 ∉ outer x.1.1} :=
      (P170.isOpen_outer.isClosed_compl).preimage (f := fun x : (Loop × Loop) × Sph => (x.1.1, x.2)) (by fun_prop)
    exact a1.inter a2
  have h2 := (isClosedMap_fst_of_compactSpace _ h1).measurableSet.compl
  have e : {q : Loop × Loop | q.2 ∈ beyond q.1} = (Prod.snd ⁻¹' inRing) ∩ (Prod.fst '' {x : (Loop × Loop) × Sph | x.2 ∈ x.1.2.trace ∧ x.2 ∉ outer x.1.1})ᶜ := by
    ext q
    show q.2 ∈ beyond q.1 ↔ q.2 ∈ inRing ∧ ¬ _
    rw [beyond_iff]
    refine and_congr_right fun _ => ⟨?_, fun h x hx => ?_⟩
    · rintro h ⟨x, ⟨h3, h4⟩, rfl⟩; exact h4 (h h3)
    · by_contra hn; exact h ⟨(q, x), ⟨hx, hn⟩, rfl⟩
  rw [e]
  exact (measurable_snd measurableSet_inRing).inter h2

def pushedO (x : Src) : Measure Loop := (pushed x).map P792.flipLoop
def seenO (x : Src) : Measure Loop := (P13.counting x.1.1).restrict (beyond x.1.2.1)

theorem measurable_pushedO : Measurable pushedO := (Measure.measurable_map _ P792.measurable_flipLoop).comp measurable_pushed

theorem measurable_seenO : Measurable seenO := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have m : Measurable fun q : Src × Loop => (q.1.1.2.1, q.2) := measurable_fst.fst.snd.fst.prodMk measurable_snd
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := P170.countingKernel.comap (fun x : Src => x.1.1) measurable_fst.fst) ((measurable_snd hA).inter (m measurableSet_beyond))
  convert h using 1
  funext x
  rw [seenO, Measure.restrict_apply hA]
  rfl

def relO : Set Src := {x | Function.Injective x.1.2.2 ∧ P13.counting x.2 inRingᶜ = 0 ∧ pushedO x = seenO x}

theorem measurableSet_relO : MeasurableSet relO :=
  (measurableSet_inj.preimage measurable_fst.snd.snd).inter <|
    (measurableSet_eq_fun (((Measure.measurable_coe measurableSet_inRing.compl).comp P13.counting_measurable).comp measurable_snd)
      measurable_const).inter
    (measurableSet_eq_measure measurable_pushedO measurable_seenO fun _ n => (Measure.restrict_apply_le _ _).trans_lt (counting_big _ n))

theorem relO_unique (y : LoopCollection × Loop × Cmap) (Δ Δ' : LoopCollection) (h : (y, Δ) ∈ relO) (h' : (y, Δ') ∈ relO) : Δ = Δ' := by
  obtain ⟨G, mG, hG⟩ := push_left h.1
  have mf := P792.measurable_flipLoop
  have key : ∀ Δ, (y, Δ) ∈ relO → P13.counting Δ = ((seenO (y, Δ)).map P792.flipLoop).map G := by
    intro Δ h
    rw [← h.2.2, pushedO, Measure.map_map mf mf, show P792.flipLoop ∘ P792.flipLoop = id from funext P792.flip_flip, Measure.map_id,
      pushed, Measure.map_map mG (measurable_push_right _)]
    have : ∀ᵐ M ∂P13.counting Δ, (G ∘ loopMap (lift y.2.2)) M = id M := by
      have h0 : ∀ᵐ M ∂P13.counting Δ, M ∈ inRing := h.2.1
      filter_upwards [h0] with M hM
      refine hG M (hM.trans (image_mono fun z hz => ?_))
      rw [mem_closedBall_zero_iff]; exact hz.2.le
    rw [Measure.map_congr this, Measure.map_id]
  have e : P13.counting Δ = P13.counting Δ' := (key Δ h).trans (key Δ' h').symm
  rw [← P13.recoverCollection_counting Δ, e, P13.recoverCollection_counting]

theorem exists_loopsO : ∃ f : LoopCollection × Loop × Cmap → LoopCollection, Measurable f ∧ ∀ y Δ, (y, Δ) ∈ relO → f y = Δ :=
  (graph_measurable measurableSet_relO relO_unique Prod.snd measurable_snd).2

/-- **The loops outside `L`, read through the inverted chart.** -/
def loopsO : LoopCollection × Loop × Cmap → LoopCollection := exists_loopsO.choose
theorem measurable_loopsO : Measurable loopsO := exists_loopsO.choose_spec.1

theorem loopsO_eq {Γ Δ : LoopCollection} {L : Loop} {c : Cmap} {r : ℝ} {a : ℂ → ℂ} (hr : 0 ≤ r) (hc : Function.Injective c)
    (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) (ha : ∀ z ∈ ring r, ext c z ≠ 0 ∧ a z = (ext c z)⁻¹)
    (h : LoopsThrough a (ring r) (pt '' outside pWin L) Γ Δ) : loopsO (Γ, L, c) = Δ := by
  have hrr : pt '' ring r ⊆ pt '' ring 0 := image_mono fun z hz => ⟨hr.trans_lt hz.1, hz.2⟩
  refine exists_loopsO.choose_spec.2 _ _ ⟨hc, ?_, ?_⟩
  · obtain ⟨e, he⟩ := h
    show P13.counting Δ inRingᶜ = 0
    rw [P13.counting, Measure.sum_apply _ measurableSet_inRing.compl, ENNReal.tsum_eq_zero]
    intro i
    rw [Measure.dirac_apply' _ measurableSet_inRing.compl, indicator_of_notMem]
    exact fun hh => hh ((he i).2.1.trans hrr)
  · obtain ⟨e, he⟩ := h
    have hsub : pt '' ring r ⊆ pt '' Kc := image_mono fun z hz => by rw [mem_closedBall_zero_iff]; exact hz.2.le
    have hE : EqOn (P792.ih ∘ lift c) (atInfinity a) (pt '' ring r) := by
      rintro _ ⟨z, hz, rfl⟩
      show P792.ih (lift c (pt z)) = pt (a z)
      rw [lift_pt c (mem_closedBall_zero_iff.2 hz.2.le), P792.ih_pt (ha z hz).1, (ha z hz).2]
    have hI : InjOn (lift c) (pt '' Kc) := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
      rw [lift_pt c hz, lift_pt c hw, ext_of c hz, ext_of c hw] at hzw
      exact congrArg (fun u : Kc => pt u) (hc (OnePoint.coe_injective hzw))
    let g : Loop → Loop := fun M => P792.flipLoop (loopMap (lift c) M)
    have mg : Measurable g := P792.measurable_flipLoop.comp (measurable_push_right c)
    have hl : ∀ j, occurrenceLoop (e j).1 = g (occurrenceLoop j) := fun j => by
      have hj := (he j).2.1
      refine P209.loop_eq_of_trace_eq (hΓ _) (P38.loop_map_simple P792.ih (loopMap_simple (he j).1 (hI.mono (hj.trans hsub)))) ?_
      show _ = (P792.flipLoop _).trace
      rw [P792.flipLoop, P38.loop_map_trace, loopMap_trace, (he j).2.2, ← image_comp]
      exact ((hE.mono hj).image_eq).symm
    have e0 : pushedO ((Γ, L, c), Δ) = (P13.counting Δ).map g := Measure.map_map P792.measurable_flipLoop (measurable_push_right c)
    show pushedO ((Γ, L, c), Δ) = seenO ((Γ, L, c), Δ)
    rw [e0]
    ext A hA
    have mw : MeasurableSet (beyond L) := measurableSet_beyond.preimage (measurable_const.prodMk measurable_id)
    have mA := mg hA
    show (P13.counting Δ).map g A = (P13.counting Γ).restrict (beyond L) A
    rw [Measure.map_apply mg hA, Measure.restrict_apply hA, P13.counting, P13.counting, Measure.sum_apply _ mA,
      Measure.sum_apply _ (hA.inter mw)]
    have e1 : ∀ i : Occurrence Γ, Measure.dirac (occurrenceLoop i) (A ∩ beyond L) =
        {i : Occurrence Γ | (occurrenceLoop i).trace ⊆ pt '' outside pWin L}.indicator (fun i => A.indicator (1 : Loop → ℝ≥0∞) (occurrenceLoop i)) i := by
      intro i
      rw [Measure.dirac_apply' _ (hA.inter mw)]
      by_cases h1 : (occurrenceLoop i).trace ⊆ pt '' outside pWin L <;> by_cases h2 : occurrenceLoop i ∈ A <;>
        simp [indicator, beyond, h1, h2]
    rw [tsum_congr e1, ← tsum_subtype]
    refine Eq.trans (tsum_congr fun j => ?_)
      (e.tsum_eq fun i : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ pt '' outside pWin L} => A.indicator (1 : Loop → ℝ≥0∞) (occurrenceLoop i.1))
    rw [Measure.dirac_apply' _ mA, hl j]
    rfl

end CriticalFK.P1051
