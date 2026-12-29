import CriticalFK.P2046Secure
import CriticalFK.P2046Read
import CriticalFK.P2046Units
import CriticalFK.P2127Bit

/-! P2046: from the facts for one table to the rule, at almost every sample; and the assembly. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856

/-- What the look at the entry number e is at the sample s. -/
abbrev Case.look (C : Case) (e : ℕ) (s : C.Ω × MosaicMarks) : Look := P2046.look e (C.sight s).1

theorem charts_ae (C : Case) {p : C.Ω × MosaicMarks → Prop} (h : ∀ᵐ s ∂C.law, p s) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, p s :=
  (P1621.charts_ac C.x C.c).ae_le h

theorem fit_ae (C : Case) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ᶠ j in atTop, (C.scene j s).Fit := by
  refine (ae_allCharts C.x.primary C.c _).2 fun bound => ?_
  have hS := case_stable C bound
  filter_upwards [ae_restrict_mem₀ hS.null, P2127.stage_bit C _] with s hs hb
  filter_upwards [hS.sub s hs] with j hj using ⟨⟨C.sep, hb j⟩, hj.2⟩

theorem bit_ae (h : Base) (C : Case) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ j, (C.scene j s).real.sample.2.2.2 = false := by
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  refine charts_ae C ?_
  filter_upwards [(P590.hyp_of h.1 h.2.1 (P1469.extraction_of hp).1 (P1469.extraction_of hp).2).nice] with s hs j
  exact hs.2.bit j

theorem root_inl (e : EntryMode) (T : S12.PrimaryInput) : normalTree e T [] = .inl () ↔ T [] = .inl () := by
  unfold normalTree
  cases T [] with
  | inl u => exact Iff.rfl
  | inr v => dsimp only; split_ifs <;> simp

/-- If the tree of the entry is empty in the limit, then the disk is absent for large sizes. -/
theorem absent_ae (h : Base) (C : Case) (e : ℕ) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, (Case.look C e s).2.1 [] = .inl () →
    ∀ᶠ j in atTop, entryOf (C.scene j s) e = none := by
  filter_upwards [P1772.cut_limit h.1 h.2.1 C.blocks C.sep] with s hs h0
  have h1 : (C.L.cut C.c s).2.2 (some C.b) e [] = .inl () := (root_inl _ _).1 h0
  have hc : Continuous fun A : ChartCut C.c => A.2.2 (some C.b) e [] := by fun_prop
  have h2 : Tendsto (fun j => (finiteChartCut C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2).2.2 (some C.b) e []) atTop
      (𝓝 ((C.L.cut C.c s).2.2 (some C.b) e [])) :=
    (hc.tendsto _).comp hs
  rw [h1] at h2
  have h3 : range (Sum.inl : Unit → Unit ⊕ S12.PrimaryNode) ∈ 𝓝 (Sum.inl () : Unit ⊕ S12.PrimaryNode) := isOpen_range_inl.mem_nhds ⟨(), rfl⟩
  filter_upwards [h2 h3] with j hj
  cases hd : entryOf (C.scene j s) e with
  | none => rfl
  | some d =>
    exfalso
    have hd' : cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = some d := hd
    obtain ⟨u, hu⟩ := hj
    simp only [finiteChartCut, hd', Option.map_some, Option.getD_some, callerTree, descendCaller] at hu
    cases hu

/-- What must be known on a table which is shown. -/
def Works (C : Case) (e : ℕ) (h : Table) (g : Guide) (s : C.Ω × MosaicMarks) : Prop :=
  Late C e s Copies ∧ Late C e s (Follows h g) ∧ Late C e s (Covered h) ∧ Late C e s (Right h)

variable {fill : Data → ℕ → Option S08.Filling} {pos : Data → ℕ → Slots}

theorem ok_ae (hR : ReadsSlots fill pos) (hB : Base) (C : Case) (e n : ℕ) (t : Hint)
    (hw : ∀ h g, ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Shown h (Case.look C e s) → Guided h g (Case.look C e s) → Works C e h g s) :
    ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Fits n t (Case.look C e s) →
      ∀ᶠ j in atTop, Ok fill pos e t (C.scene j s) (C.raw j s).2 := by
  rcases t with _ | ⟨h, g⟩
  · filter_upwards [fit_ae C, bit_ae hB C, absent_ae hB C e] with s a1 a2 a3 hs
    filter_upwards [a1, a3 hs] with j b1 b2
    exact ⟨a2 j, one_none hR b1 (a2 j) b2, fun q hq => by simp [ruleOf] at hq⟩
  · filter_upwards [fit_ae C, bit_ae hB C, hw h g] with s a1 a2 a3 hs
    obtain ⟨c1, c2, c3, c4⟩ := a3 hs.1 hs.2.1
    filter_upwards [a1, c1, c2, c3, c4] with j b1 b2 b3 b4 b5
    have := one_table (U := (C.raw j s).2) hR b1 (a2 j) (e := e) (h := h) (g := g) rfl (fun B hB => by
      obtain ⟨r, hr, hB⟩ := List.mem_flatMap.1 hB
      exact (hs.1.balls r hr).2 B hB) fun d hd => ⟨b2 d hd, b3 d hd, b4 d hd, b5 d hd⟩
    exact ⟨a2 j, this⟩

/-- **The assembly.** -/
theorem locates_of (hR : ReadsSlots fill pos) (hB : Base) (e : ℕ)
    (hw : ∀ C : Case, ∀ h g, ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Shown h (Case.look C e s) → Guided h g (Case.look C e s) → Works C e h g s)
    (hh : ∀ C : Case, ∀ n : ℕ, ∀ᵐ s ∂allChartMeasure C.x.primary C.c, (Case.look C e s).2.1 [] ≠ .inl () →
      ∃ h, Shown h (Case.look C e s) ∧ ∀ r ∈ h, ∀ B ∈ r.2.2, (4 * B.2.2 : ℝ) ≤ 1 / (n + 1))
    (hg : ∀ C : Case, ∀ h, ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Shown h (Case.look C e s) → ∃ g, Guided h g (Case.look C e s)) :
    Locates fun _ => InDisk e := by
  have ml : Measurable (P2046.look e) := by
    refine ((measurable_pi_apply e).comp measurable_snd.fst.snd.fst).prodMk (((measurable_pi_apply e).comp measurable_snd.fst.snd.snd).prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp measurable_snd.snd))
  refine ⟨fun n h => {σ | Fits n ((Encodable.decode h).getD none) (P2046.look e σ.1)}, fun _ h => ruleAt fill pos e h,
    fun n h => (ml.comp measurable_fst) (fits_measurable n _), fun _ h => ruleAt_measurable fill pos e h,
    fun r hr n h σ u => ?_, fun C Z _ => ⟨?_, fun n h bound => ?_⟩⟩
  · change Fits n _ (P2046.look e (convertSignature r σ)) ↔ Fits n _ (P2046.look e σ)
    rw [look_convert]; exact fits_conv hr n _ _
  · filter_upwards [ae_all_iff.2 (hh C), ae_all_iff.2 (hg C)] with s a1 a2 _ n
    by_cases h0 : (Case.look C e s).2.1 [] = .inl ()
    · refine ⟨Encodable.encode (none : Hint), ?_⟩
      rw [Encodable.encodek]; exact h0
    · obtain ⟨h, h1, h2⟩ := a1 n h0
      obtain ⟨g, h3⟩ := a2 h h1
      refine ⟨Encodable.encode (some (h,g) : Hint), ?_⟩
      rw [Encodable.encodek]; exact ⟨h1, h3, h2⟩
  · obtain ⟨R, mR, hRe⟩ := look_read hB C e
    refine (secure_of hR C e n h bound (V := {s | Fits n ((Encodable.decode h).getD none) (Case.look C e s)})
      (A := R ⁻¹' {v | Fits n ((Encodable.decode h).getD none) v}) (mR (fits_measurable n _)) ?_ ?_ ?_ Z).mono (fun s hs => hs.2) fun j => subset_rfl
    · intro T g ht s hs B hB
      change Fits n _ _ at hs
      rw [ht] at hs
      obtain ⟨r, hr, hB⟩ := List.mem_flatMap.1 hB
      exact hs.2.2 r hr B hB
    · filter_upwards [hRe] with s hs
      change Fits n _ (R _) ↔ Fits n _ (P2046.look e (C.sight s).1)
      rw [hs]
    · exact ok_ae hR hB C e n _ fun h g => hw C h g

end CriticalFK.P2046
#print axioms CriticalFK.P2046.locates_of
