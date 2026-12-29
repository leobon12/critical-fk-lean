import CriticalFK.P1856Limit
import CriticalFK.P1856Locate

/-! P1856: Lemma 7.20 in the repaired form from the finite facts: all places are found (`Finds`), scenes settle, two candidates are glued alike
near the test, and the costs depend only on the glued picture. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01 P705

/-- For z = 0, a = 1 nothing moves. -/
theorem still_places {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) (L : BlockLimits Ω)
    (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) :
    P1625.movedSignature 0 1 (localSignature g x L c b s) = localSignature g x L c b s := by
  have hi : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
  have ha : P701.affineSphere 0 1 = id := by rw [P701.affineSphere, hi]; exact OnePoint.map_id
  have h1 : P1625.movedPlaces 0 1 (blockPlaces g x c b s) = blockPlaces g x c b s := by
    funext r i
    simp only [P1625.movedPlaces, blockPlaces, ha, image_id, decide_eq_true_eq]
    refine decide_eq_decide.2 ⟨fun ⟨i', h1, h2⟩ => h2.mono (inter_subset_inter_right _ h1), fun h => ⟨i, subset_rfl, h⟩⟩
  simp only [P1625.movedSignature, localSignature, h1]

variable {see : ℕ → ℕ → Set (LocalSignature × BlockPayload)} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry}

theorem Case.reads (C : Case) (hF : C.F = stageReaders (reading rule) C.T) (hE : C.Exact) (hs : C.Settles)
    (hT : ∀ e, Transfers e) (hf : Finds see rule) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ C.Protects K →
      finalReader see K (C.sight s) = movedProfiles C.z C.a K (surfaceProfiles C.g C.x C.T s.1) := by
  have hq (q : ℕ) : testSupport (supportCoordinate K q) ⊆ K := P705.support_coordinate K q
  have h1 : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ q l e, s ∈ C.Protects K →
      finalValue see l (supportCoordinate K q) e (C.sight s) = C.goal (supportCoordinate K q) l e (markedReading C.x C.T s) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun e => (ae_allCharts C.x.primary C.c _).2 fun bound =>
      C.value_eq hF hE hs hT hf hK (hq q) l e bound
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

/-- The repaired Lemma 7.20 with the moved clause, from the finite facts. -/
theorem moving_of (hl : Locates fun _ _ _ _ => True) (hs : ∀ C : Case, C.Settles) (hE : ∀ C : Case, C.Exact)
    (hT : ∀ e, Transfers e) : MovingReadout := by
  obtain ⟨see, rule, hf⟩ := finds_of hl
  have hm : IsMovedReading (reading rule) := by
    intro g hg K hK
    refine ⟨finalReader see K, ⟨fun _ _ => finalReader_measurable hf K, fun r hr _ _ σ u => finalReader_units hf K r hr σ u, ?_⟩, ?_⟩
    · intro κ Ω _ x T L hx c hc b
      let C : Case := ⟨κ, Ω, x, T, stageReaders (reading rule) T, L, hx, g, hg, 0, 1, one_ne_zero, c, hc, b⟩
      have hi : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
      filter_upwards [C.reads rfl (hE C) (hs C) hT hf hK] with s h hp
      have h1 : s ∈ C.Protects K := by
        change I01.BlockProtects g x c b ((fun w : ℂ => 0 + 1 * w) '' K) s
        rw [hi, image_id]; exact hp
      have h2 : C.sight s = (localSignature g x L c b s,(L.actual c b s).2) := by
        change (P1625.movedSignature 0 1 (localSignature g x L c b s),(L.actual c b s).2) = _
        rw [still_places]
      rw [← h2, h h1]
      exact (P556.moved_eq (z := 0) (a := 1) (Homeomorph.refl _) (fun w => by simp) hK _ _ _ (fun _ _ => rfl) T).symm
    · intro z a ha κ Ω _ x T L hx c hc b
      exact (⟨κ, Ω, x, T, stageReaders (reading rule) T, L, hx, g, hg, z, a, ha, c, hc, b⟩ : Case).reads rfl (hE _) (hs _) hT hf hK
  exact ⟨reading rule, profile_of_moved (fun u c b => reading_borel hf.ruleBorel u c b) (reading_local rule) hm, hm⟩

end CriticalFK.P1856
