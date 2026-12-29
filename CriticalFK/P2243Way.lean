import CriticalFK.P2243Slots
import CriticalFK.P1856Locate

/-! P2243, Way B: `Heads` holds as soon as raw block and tape show the head (after `P1856Limit`, `P1856Moving`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2243
open I01 P705 P1856

section
variable {see : ℕ → ℕ → Set (LocalSignature × BlockPayload)} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry} {read : Data × BlockSeeds → ℕ}

theorem value_eq (C : Case) (hF : C.F = stageReaders (reading read rule) C.T) (hE : P2052.ExactR C) (hs : C.Settles) (hc : Shuts C) (hr : Reads read C) (hT : ∀ e, Transfers e)
    (hf : Finds see rule) {K : Set ℂ} (hK : IsCompact K) {q : ℕ} (hq : testSupport q ⊆ K) (l : ℕ) (e : Bool) (bound : ℕ) :
    ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), s ∈ C.Protects K →
      finalValue see l q e (C.sight s) = C.goal q l e (markedReading C.x C.T s) := by
  have hS := stable C hF bound
  have := (P1290.nice_joint C.c).bo
  have := (P1290.nice_joint C.c).pm
  let f : ℕ → BlockJoint C.c → ℝ≥0∞ := fun m => slotOf C.b (place m l (if e then 1 else 0))
  have hfc (m : ℕ) : Continuous (f m) := slotOf_continuous _ _
  have hY : Measurable (C.goal q l e) := P595.target_measurable _ _ _ _ _ _
  have hup := ae_restrict_of_ae (s := stableChartEvent C.x.primary C.c bound) (C.profile_high l e)
  have hupper : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ k m, s ∈ C.Seen see q k m →
      f m (C.limitAt s) ≤ C.goal q l e (markedReading C.x C.T s) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun m => ?_
    obtain ⟨q', k', hi, h1⟩ := below_secure C hF hs hc hr hf q k m l e bound
    refine hS.upper hY (hfc m) (fun j => (C.values_measurable e l q' k' j).aemeasurable) h1 ?_
    filter_upwards [hup] with s hs
    exact (le_iSup (fun k' => limsup (fun j => P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k')) atTop) k').trans
      ((hs q').le.trans (le_iSup₂ (f := fun q' (_ : TestInto C.z C.a (testCode q) (testCode q')) =>
        if e then ((markedReading C.x C.T s).2 C.g l q').2.1 else ((markedReading C.x C.T s).2 C.g l q').1.1) q' hi))
  have hfine : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), s ∈ C.Protects K →
      ∃ k₀, ∀ k ≥ k₀, ∃ m, s ∈ C.Seen see q k m := by
    have h1 : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ k, 1 ≤ k ∧ Good q k →
        s ∈ C.Protects (Zone q k) → ∃ m, C.sight s ∈ visible see q k m := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : 1 ≤ k ∧ Good q k
      · filter_upwards [finer C hF hE hs hc hr hT hf hk.1 hk.2 bound] with s h _ using h
      · exact Eventually.of_forall fun s h => absurd h hk
    filter_upwards [h1] with s h1 hp
    obtain ⟨k₀, h2⟩ := eventually_atTop.1 (C.protects_zone hK hq hp)
    refine ⟨max k₀ 1, fun k hk => ?_⟩
    obtain ⟨h3, h4⟩ := h2 k ((le_max_left _ _).trans hk)
    obtain ⟨m, hm⟩ := h1 k ⟨(le_max_right _ _).trans hk, h3⟩ h4
    exact ⟨m, h4, hm⟩
  have hlower : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ K₀, s ∈ C.Protects K →
      C.goal q l e (markedReading C.x C.T s) ≤ ⨆ (k) (m) (_ : s ∈ C.Seen see q (K₀ + k) m), f m (C.limitAt s) := by
    refine ae_all_iff.2 fun K₀ => hS.lower hY hfc
      (W := fun i j s => if TestInto C.z C.a (testCode q) (testCode i.unpair.1) then
        P595.side e (surfaceValues C.g C.x C.T j s.1 l i.unpair.1 i.unpair.2) else 0)
      (V := fun m k => C.Seen see q (K₀ + k) m) (Prot := C.Protects K) (fun i j => ?_) (fun i => ?_) ?_
      (Eventually.of_forall fun s => ?_)
    · by_cases hi : TestInto C.z C.a (testCode q) (testCode i.unpair.1)
      · simpa only [hi, ite_true] using (C.values_measurable e l _ _ j).aemeasurable
      · simpa only [hi, ite_false] using aemeasurable_const
    · by_cases hi : TestInto C.z C.a (testCode q) (testCode i.unpair.1)
      · obtain ⟨k₁, hk⟩ := above_secure C hF hs hc hr hf hi i.unpair.2 l e bound
        refine ⟨k₁, fun k hk' m => ?_⟩
        simp only [hi, ite_true]
        exact hk (K₀ + k) (by omega) m
      · refine ⟨0, fun k _ m => ?_⟩
        simpa only [hi, ite_false, not_lt_zero, ofPred_false] using P595.secure_empty _
    · filter_upwards [hfine] with s h hp
      obtain ⟨k₀, hk⟩ := h hp
      exact ⟨k₀, fun k hk' => hk (K₀ + k) (by omega)⟩
    · refine iSup₂_le fun q' hi => ?_
      rw [C.profile_low]
      refine iSup_le fun k' => le_iSup_of_le (Nat.pair q' k') ?_
      simp only [Nat.unpair_pair, hi, ite_true, le_refl]
  filter_upwards [hupper, hlower] with s h1 h2 hp
  refine le_antisymm ?_ (le_iInf fun K₀ => (h2 K₀ hp).trans ?_)
  · obtain ⟨K₀, h3⟩ := eventually_atTop.1 (C.protects_zone hK hq hp)
    exact iInf_le_of_le K₀ (iSup_le fun k => iSup_le fun m => iSup_le fun hm => h1 (K₀ + k) m ⟨(h3 _ (by omega)).2, hm⟩)
  · exact iSup_mono fun k => iSup_mono fun m => iSup_mono' fun hm => ⟨hm.2, le_rfl⟩

theorem reads (C : Case) (hF : C.F = stageReaders (reading read rule) C.T) (hE : P2052.ExactR C) (hs : C.Settles) (hc : Shuts C) (hr : Reads read C)
    (hT : ∀ e, Transfers e) (hf : Finds see rule) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ C.Protects K →
      finalReader see K (C.sight s) = movedProfiles C.z C.a K (surfaceProfiles C.g C.x C.T s.1) := by
  have hq (q : ℕ) : testSupport (supportCoordinate K q) ⊆ K := P705.support_coordinate K q
  have h1 : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ q l e, s ∈ C.Protects K →
      finalValue see l (supportCoordinate K q) e (C.sight s) = C.goal (supportCoordinate K q) l e (markedReading C.x C.T s) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun e => (ae_allCharts C.x.primary C.c _).2 fun bound =>
      value_eq C hF hE hs hc hr hT hf hK (hq q) l e bound
  have h2 : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ a q, (surfaceProfiles C.g C.x C.T s.1 a q).1.1 =
      (surfaceProfiles C.g C.x C.T s.1 a q).1.2 ∧ (surfaceProfiles C.g C.x C.T s.1 a q).2.1 = (surfaceProfiles C.g C.x C.T s.1 a q).2.2 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (C.blocks.2.2.1 C.g).2.2.2)
  filter_upwards [h1, h2] with s h1 h2 hp
  funext l q
  have e1 := h1 q l false hp
  have e2 := h1 q l true hp
  change ((_, _), (_, _)) = movedTest C.z C.a (surfaceProfiles C.g C.x C.T s.1 l) (supportCoordinate K q)
  rw [e1, e2]
  have h3 (q' : ℕ) := h2 l q'
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [Case.goal, P595.target, movedTest, Prod.fst_iSup, Prod.snd_iSup, ite_true, Bool.false_eq_true, ite_false, markedReading, h3]

end

/-- If raw block and tape show the head, then `Heads` holds. -/
theorem heads_of_seen (h : HeadSeen) : Heads := by
  intro _ hl hs hE hc' hT
  obtain ⟨read, ha, hr⟩ := h
  obtain ⟨see, rule, hf⟩ := finds_of hl
  have hm : IsMovedReading (reading read rule) := by
    intro g hg K hK
    refine ⟨finalReader see K, ⟨fun _ _ => finalReader_measurable hf K, fun r hr _ _ σ u => finalReader_units hf K r hr σ u, ?_⟩, ?_⟩
    · intro κ Ω _ x T L hx c hc b
      let C : Case := ⟨κ, Ω, x, T, stageReaders (reading read rule) T, L, hx, g, hg, 0, 1, one_ne_zero, c, hc, b⟩
      have hi : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
      filter_upwards [reads C rfl (hE C) (hs C) (hc' C) (hr C) hT hf hK] with s h hp
      have h1 : s ∈ C.Protects K := by
        change I01.BlockProtects g x c b ((fun w : ℂ => 0 + 1 * w) '' K) s
        rw [hi, image_id]; exact hp
      have h2 : C.sight s = (localSignature g x L c b s,(L.actual c b s).2) := by
        change (P1625.movedSignature 0 1 (localSignature g x L c b s),(L.actual c b s).2) = _
        rw [still_places]
      rw [← h2, h h1]
      exact (P556.moved_eq (z := 0) (a := 1) (Homeomorph.refl _) (fun w => by simp) hK _ _ _ (fun _ _ => rfl) T).symm
    · intro z a ha κ Ω _ x T L hx c hc b
      exact reads (⟨κ, Ω, x, T, stageReaders (reading read rule) T, L, hx, g, hg, z, a, ha, c, hc, b⟩ : Case) rfl (hE _) (hs _) (hc' _) (hr _) hT hf hK
  exact ⟨reading read rule, profile_of_moved (fun u c b => reading_borel ha hf.ruleBorel u c b) (reading_local read rule) hm, hm⟩

end CriticalFK.P2243
