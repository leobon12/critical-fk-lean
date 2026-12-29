import CriticalFK.P1829
import CriticalFK.P1302Tape
import CriticalFK.P594Exact
import CriticalFK.P1340Entry

/-! P1859. One entry of `P704.poolOf` is uniform for the laws of both kinds of surfaces (`entry_law`), and the labels of a fresh caller
(`fresh_label`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1859
open I01 P704 P1829 P1302

instance pool_prob : IsProbabilityMeasure poolLaw := by unfold poolLaw; infer_instance

/-! The law. -/

/-- The event that the entry at a lies in S. -/
def entry (a : S12.Address) (S : Set Slot) : Set (PalmSample × Pool) := {q | poolOf q.1 q.2 a ∈ S}

theorem entry_measurable (a : S12.Address) {S : Set Slot} (hS : MeasurableSet S) : MeasurableSet (entry a S) := by
  have hn : ∀ k, Nonempty (FiniteSample k × ST1.Flag (ST4.size k)) := fun k => by
    obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (ST1.sampleMeasure (ST4.size k))
    exact ⟨((s,0),default)⟩
  let r (k : ℕ) (x : PalmSample) : FiniteSample k × ST1.Flag (ST4.size k) := if h : x.1 = k then h ▸ x.2 else (hn k).some
  have hr : ∀ k, Measurable (r k) := by
    intro k
    apply P191.measurable_sigma_out
    intro i
    by_cases h : i = k
    · subst h
      simp only [r, dite_true]
      exact measurable_id
    · simp only [r, h, dite_false]
      exact measurable_const
  let T (k : ℕ) (t : ST1.Flag (ST4.size k)) : Set (PalmSample × Pool) := {q | q.1.1 = k} ∩ ({q | (r k q.1).2 = t} ∩
    {q | poolOf ⟨k,(((r k q.1).1.1,(r k q.1).1.2),t)⟩ q.2 a ∈ S})
  have h1 : Measurable fun x : PalmSample => x.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  have e : entry a S = ⋃ k, ⋃ t, T k t := by
    ext ⟨⟨k, y, t⟩, e⟩
    simp only [T, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨k, t, rfl, by simp [r], by simpa [r, entry] using h⟩
    · rintro ⟨k', t', h1, h2, h3⟩
      obtain rfl : k = k' := h1
      obtain rfl : t = t' := by simpa [r] using h2
      simpa [r, entry] using h3
  rw [e]
  refine .iUnion fun k => .iUnion fun t => ((h1.comp measurable_fst) (measurableSet_singleton k)).inter (.inter ?_ ?_)
  · exact ((measurable_snd.comp ((hr k).comp measurable_fst))) (measurableSet_singleton t)
  · have h2 : Measurable fun q : PalmSample × Pool => ((r k q.1).1.1,((r k q.1).1.2,q.2)) := by
      have := (hr k).comp (measurable_fst : Measurable (Prod.fst : PalmSample × Pool → PalmSample))
      exact this.fst.fst.prodMk (this.fst.snd.prodMk measurable_snd)
    exact ((measurable_pi_apply a).comp ((pool_measurable t).snd.comp h2)) hS

/-- Drawing the tape again does not change the source of the Palm laws. -/
theorem redraw_palm {G : PalmSample → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, ∫⁻ u, G (setTape x u) ∂seedsLaw ∂palmSource = ∫⁻ x, G x ∂palmSource := by
  have h : Measurable fun x => ∫⁻ u, G (setTape x u) ∂seedsLaw := (hG.comp setTape_measurable).lintegral_prod_right'
  rw [lintegral_palm _ h, lintegral_palm _ hG]
  refine tsum_congr fun k => lintegral_congr fun t => lintegral_congr fun s => ?_
  change ∫⁻ _, ∫⁻ u', G ⟨k,((s,u'),t)⟩ ∂seedsLaw ∂seedsLaw = _
  rw [lintegral_const, measure_univ, mul_one]

/-- For a fixed map and flag the entry is uniform. -/
theorem entry_tape (a : S12.Address) {S : Set Slot} (hS : MeasurableSet S) (x : PalmSample) :
    ∫⁻ u, poolLaw {e | (setTape x u,e) ∈ entry a S} ∂seedsLaw = slotLaw S := by
  obtain ⟨k, ⟨y, u0⟩, t⟩ := x
  have h1 := free_law (rule t y)
  have hf : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => S08.fairSide) := by
    rw [← signs_law]; exact (Measure.isProbabilityMeasure_map_iff signs_measurable.aemeasurable).2 inferInstance
  have h2 : MeasurePreserving (fun p : Pool => p a) poolLaw slotLaw := measurePreserving_eval_infinitePi (fun _ : S12.Address => slotLaw) a
  have h3 := (h2.comp (measurePreserving_snd (μ := Measure.infinitePi fun _ : ℕ => S08.fairSide) (ν := poolLaw))).comp h1
  have hD : MeasurableSet {p : Seeds × Pool | (setTape ⟨k,((y,u0),t)⟩ p.1,p.2) ∈ entry a S} :=
    ((setTape_measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd) (entry_measurable a hS)
  rw [← h3.measure_preimage hS.nullMeasurableSet]
  refine Eq.trans (Measure.prod_apply hD).symm (congrArg _ ?_)
  ext p
  exact iff_of_eq (congrArg (fun q : Pool => q a ∈ S) (poolOf_eq t y p.1 p.2))

theorem entry_weighted (a : S12.Address) {S : Set Slot} (hS : MeasurableSet S) {w : PalmSample → ℝ≥0∞} (hw : Measurable w)
    (ht : ∀ x u, w (setTape x u) = w x) (c : ℝ≥0∞) [hp : IsProbabilityMeasure (c • palmSource.withDensity w)] :
    ((c • palmSource.withDensity w).prod poolLaw) (entry a S) = slotLaw S := by
  have mE := entry_measurable a hS
  have m1 : Measurable fun x => poolLaw {e | (x,e) ∈ entry a S} := measurable_measure_prodMk_left mE
  have hs : SFinite palmSource := by unfold palmSource finiteLaw; infer_instance
  have h1 : ∫⁻ x, w x * poolLaw {e | (x,e) ∈ entry a S} ∂palmSource = (∫⁻ x, w x ∂palmSource) * slotLaw S := by
    refine (redraw_palm (hw.mul m1)).symm.trans ?_
    rw [← lintegral_mul_const _ hw]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, ht]
    have m2 : Measurable fun u : Seeds => poolLaw {e | (setTape x u,e) ∈ entry a S} :=
      m1.comp (setTape_measurable.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul _ m2, entry_tape a hS]
  have h2 : c * ∫⁻ x, w x ∂palmSource = 1 := by
    have := hp.measure_univ
    rwa [Measure.smul_apply, withDensity_apply _ .univ, Measure.restrict_univ] at this
  rw [Measure.prod_apply mE, lintegral_smul_measure]
  refine (congrArg (c • ·) (lintegral_withDensity_eq_lintegral_mul _ hw m1)).trans ?_
  change c * ∫⁻ x, w x * poolLaw {e | (x,e) ∈ entry a S} ∂palmSource = _
  rw [h1, ← mul_assoc, h2, one_mul]

/-- **One entry of the completed pool is uniform.** -/
theorem entry_law {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) (a : S12.Address)
    {S : Set Slot} (hS : MeasurableSet S) : pooledLaw x {p | poolOf (x.primary.finite j p.1) p.2 a ∈ S} = slotLaw S := by
  have key : Measurable (x.primary.finite j) ∧ IsProbabilityMeasure x.primary.law ∧ ∃ c : ℝ≥0∞, ∃ w : PalmSample → ℝ≥0∞, Measurable w ∧
      (∀ x u, w (setTape x u) = w x) ∧ x.primary.law.map (x.primary.finite j) = c • palmSource.withDensity w := by
    cases κ with
    | free =>
      have h : IsPrimaryExtraction x.primary := hx.1.1.1
      exact ⟨(h.2.1 j).2.1, h.2.2.1.1, _, _, P659.palmWeight_measurable (x.primary.scale j), fun _ _ => rfl, (h.2.1 j).2.2⟩
    | unit n =>
      have h : IsUnitPrimaryExtraction n x.primary := hx.1
      have mn := P594.measurableSet_size (n j)
      refine ⟨(h.2.2.1 j).1, h.2.2.2.1.1, (∫⁻ z, palmWeight (x.primary.scale j) z ∂((finiteLaw (n j)).prod Measure.count).map (Sigma.mk (n j)))⁻¹, (P594.sizeSet (n j)).indicator (palmWeight (x.primary.scale j)),
        (P659.palmWeight_measurable _).indicator mn, fun _ _ => rfl, (h.2.2.1 j).2.trans ?_⟩
      unfold exactPalmLaw S15.weightedPrototype
      rw [withDensity_indicator mn, P594.palmSource_restrict]
  obtain ⟨hm, hp, c, w, hw, ht, e⟩ := key
  have hq : IsProbabilityMeasure (c • palmSource.withDensity w) := by
    rw [← e]; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  have hf : Measurable (Prod.map (x.primary.finite j) (id : Pool → Pool)) := hm.prodMap measurable_id
  have e2 : (x.primary.law.map (x.primary.finite j)).prod poolLaw = (pooledLaw x).map (Prod.map (x.primary.finite j) id) := by
    rw [pooledLaw, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  rw [← entry_weighted a hS hw ht c, ← e, e2, Measure.map_apply hf (entry_measurable a hS)]
  rfl

/-! Labels of fresh callers. -/

theorem terminal_old {k : ℕ} {x : FiniteSample k} {c d : FanCaller (ST1.representative x.1.1)} (h : terminalCaller x c = some d) :
    d.fresh = false := by
  unfold terminalCaller at h
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split_ifs at h
  cases h; rfl

theorem finite_plain {x : PalmSample} {b : S12.Address} {c} (h : finiteCaller x b = some c) : P1340.Plain x.2.1 c := by
  induction b using P964.name_induction with
  | h0 => obtain ⟨D, rfl⟩ := root_fresh (.inl rfl) h; exact fun _ => rfl
  | h1 => obtain ⟨D, rfl⟩ := root_fresh (.inr rfl) h; exact fun _ => rfl
  | h2 b i _ =>
    rw [P873.finiteCaller_child] at h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    have h := List.mem_of_getElem? h
    simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at h
    rcases h with ⟨e, -, rfl⟩ | h
    · exact P1340.detached_plain _ _ _
    · intro hf; rw [terminal_old h] at hf; cases hf

/-- A label of a fresh disk is source plus target, up to an integer and two slots. -/
theorem fresh_label {k : ℕ} (y : FiniteSample k) (D : EmbeddedDisk (ST1.representative y.1.1)) (pos : Bool) (hD : D.boundary.Nodup)
    (hp : 0 < D.filling.1) (i : ℕ) (hs : sourceSeed y.2 D.key ∈ Ico (0:ℝ) 1) (ht : targetSeed y.2 D.key i ∈ Ico (0:ℝ) 1) :
    ∃ s, (freshCaller y D pos).targetAt y i = some s ∧ ∃ m : ℤ,
      |(D.boundary.idxOf s : ℝ) / D.filling.1 - sourceSeed y.2 D.key - targetSeed y.2 D.key i - m| ≤ 2 / D.filling.1 := by
  set N := D.filling.1
  set σ := sourceSeed y.2 D.key
  set τ := targetSeed y.2 D.key i
  have hl : D.boundary.length = N := P656.boundary_length D
  obtain ⟨u, u1, u2⟩ := P655.slot_val hp hs.1 hs.2
  obtain ⟨v, v1, v2⟩ := P655.slot_val hp ht.1 ht.2
  have hr : (D.boundary.rotate (u : ℕ)).length = N := by rw [List.length_rotate, hl]
  have hlt : ((v : ℕ) + u) % D.boundary.length < D.boundary.length := Nat.mod_lt _ (by omega)
  refine ⟨D.boundary[((v : ℕ) + u) % D.boundary.length], ?_, ?_⟩
  · have e : (freshCaller y D pos).originalRim = D.boundary.rotate (u : ℕ) := by
      change D.boundary.rotate (((cyclicSlot N σ).map Fin.val).getD 0) = _
      rw [u1]; rfl
    unfold FanCaller.targetAt
    rw [e, hr]
    change (cyclicSlot N τ).bind _ = _
    rw [v1, Option.bind_some, List.getElem?_eq_getElem (by rw [hr]; exact v.isLt), List.getElem_rotate]
  · rw [hD.idxOf_getElem _ hlt, hl]
    have hN : (0:ℝ) < N := by exact_mod_cast hp
    have h0 := Nat.mod_add_div ((v : ℕ) + u) N
    generalize ((v : ℕ) + u) / N = q at h0
    refine ⟨-(q : ℤ), ?_⟩
    have h1 : ((((v : ℕ) + u) % N : ℕ) : ℝ) = (v : ℕ) + (u : ℕ) - N * q := by
      have : ((((v : ℕ) + u) % N : ℕ) : ℝ) + N * q = (v : ℕ) + (u : ℕ) := by exact_mod_cast h0
      linarith
    have a1 := Nat.floor_le (a := σ * N) (mul_nonneg hs.1 hN.le)
    have a2 := Nat.lt_floor_add_one (σ * N)
    have b1 := Nat.floor_le (a := τ * N) (mul_nonneg ht.1 hN.le)
    have b2 := Nat.lt_floor_add_one (τ * N)
    rw [← u2] at a1 a2
    rw [← v2] at b1 b2
    push_cast
    rw [h1, show (((v : ℕ) : ℝ) + (u : ℕ) - N * q) / N - σ - τ - -(q : ℝ) =
      (((u : ℕ) - σ * N) + ((v : ℕ) - τ * N)) / N by field_simp; ring, abs_div, abs_of_pos hN]
    gcongr
    rw [abs_le]; constructor <;> linarith

end CriticalFK.P1859
