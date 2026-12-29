import CriticalFK.P438Finite
import CriticalFK.P281Chain
import CriticalFK.P435Reflect
import CriticalFK.S41StatementsFirst
import MoT.S13VF

/-! P435, part 3: the lengths read from the ordered chains of surfaces. `P438.ess`, `P438.total` (the essential value over the dilated
charts) give the outer lengths of the two sides of a good cut, and the lengths of the beads and chains of the families. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S13V
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435
open S41 P438

variable {p : Cut} {d : Side → CutData} {s : Side} {F : Bead 2 → ℝ≥0∞}

/-- The ordered chain of a simple chord is read from any list. -/
theorem side_list (hp : IGBlueprint.Lib.N5_3Fin.Good p.2) (hd : S41.IsCut 2 p.raw d) (s : Side) : p.side 2 s = plainBeads 2 (d s).out :=
  (S13C0.sector_chain (γ := 2) (r := p.raw) (S13C0.labelled_single _) (sideOf s) fun i l h c e => by
    obtain ⟨-, e'⟩ := S13C0.single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact S13C0.goodWalls_chord (c := fun _ => p.2) hp.1 (S13C1.outwards hp) _).2 _ (hd s)

theorem len_bank (s : Side) (h : HField) : len 2 s h = S41.bank 2 h s (Ioi 0) := by
  unfold S41.bank
  rw [Measure.restrict_apply_self, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
  rfl

theorem outer_dil (F : SphereMap) (s : Side) {a : ℝ} (ha : 0 < a) :
    Anc.outerImage (F ∘ dilation a) s (Ioi 0) = Anc.outerImage F s (Ioi 0) := by
  ext v
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨a * x, mul_pos ha hx, ?_⟩
    rw [← e]
    show _ = F (dilation a (realPt (s.sign * x)))
    rw [S12E1.dil_real]
    congr 2; ring
  · rintro ⟨x, hx, e⟩
    refine ⟨a⁻¹ * x, mul_pos (inv_pos.2 ha) hx, ?_⟩
    rw [← e]
    show F (dilation a (realPt (s.sign * (a⁻¹ * x)))) = _
    rw [S12E1.dil_real]
    congr 2; field_simp

/-- The outer bank of a listed piece has the same length in all dilated charts. -/
theorem piece_outer (H : GoodCut 2 p) (hd : S41.IsCut 2 p.raw d) (s : Side) {m : ℕ} {l : ℝ} {g : HField} (hm : (d s).out m = some (l, g))
    {a : ℝ} (ha : 0 < a) : len 2 s (chg 2 hWin (mulChart (a : ℂ)) g) = len 2 s g := by
  set d' := Function.update d s (redo 2 (d s) fun _ => a) with hd'
  have h' : S41.IsCut 2 p.raw d' := fun t => by
    by_cases ht : t = s
    · subst ht; rw [hd', Function.update_self]; exact redo_of (hd t) fun _ => ha
    · rw [hd', Function.update_of_ne ht]; exact hd t
  have es : d' s = redo 2 (d s) fun _ => a := by rw [hd', Function.update_self]
  have hm' : (d' s).out m = some (l, chg 2 hWin (mulChart (a : ℂ)) g) := by
    rw [es]; simp only [redo]; rw [hm]; rfl
  obtain ⟨l0, h0, c0, e0, -, -⟩ := (hd s).1 m l g hm
  have k1 := (H.2.2.2 d hd).2.outer s m l g hm l0 h0 c0 e0 (Ioi 0) Subset.rfl measurableSet_Ioi
  have k2 := (H.2.2.2 d' h').2.outer s m l _ hm' l0 h0 c0 (by rw [es]; exact e0) (Ioi 0) Subset.rfl measurableSet_Ioi
  rw [len_bank, len_bank, k1, k2, es]
  exact congrArg _ (outer_dil _ s ha)

/-- **The outer length of a side of a good cut, read from the ordered chain of surfaces.** -/
theorem total_outer (ht : CriticalFK.S41.Cut_totals) (H : GoodCut 2 p) (s : Side) (hF : ∀ h, F (Bead.of 2 h) = ess (len 2 s) h) :
    total F (p.side 2 s) = len 2 s p.1 := by
  obtain ⟨d, hd⟩ := H.2.2.1
  rw [← (ht p d H hd).1 s, side_list ⟨H.1, H.2.1⟩ hd s, total_plain]
  refine tsum_congr fun m => ?_
  rcases h : (d s).out m with _ | ⟨l, g⟩
  · rfl
  · show F (Bead.of 2 g) = len 2 s g
    rw [hF]; exact ess_eq fun a ha => piece_outer H hd s h ha

/-! ## The families -/

theorem ae_same_beadBy (W : ℝ) (s : Side) (l : ℝ) : ∀ᵐ h ∂beadBy 2 W s l, SameLen h := by
  unfold beadBy
  refine Measure.ae_smul_measure ?_ _
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  have a' : AEMeasurable (fun ω => setLen 2 s l (beadShape 2 W ω)) (noise.withDensity fun ω => len 2 s (beadShape 2 W ω) ^ rate 2 W) :=
    ((measurable_setLen s l).comp_aemeasurable (P281.aem_shape 2 W)).mono_ac (withDensity_absolutelyContinuous _ _)
  refine S15O3.ae_map_law a' ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_same_shape W] with ω h using h.shift _

theorem ae_same_chainBy (s : Side) (T : ℝ) : ∀ᵐ r ∂chainBy 2 1 s T, ∀ n q, r n = some q → SameLen q.2 := by
  unfold chainBy
  refine Measure.ae_smul_measure ?_ _
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  refine S15O3.ae_map_law (P281.measurable_setChain 2 s T).aemeasurable ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [ae_chain] with r H n q hq
  obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.1 hq
  unfold upTo at hq'
  split_ifs at hq'
  exact (H n q' hq').shift _

theorem measurable_upTo₂ : Measurable fun p : ℝ × RawChain HField => upTo p.1 p.2 :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le ((measurable_lab n).comp measurable_snd) measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

theorem ae_same_upTo : ∀ᵐ r ∂chainUpTo 2 1, ∀ n q, r n = some q → SameLen q.2 := by
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  unfold chainUpTo
  refine S15O3.ae_map_law measurable_upTo₂.aemeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_chain] with r H n q hq
  simp only [upTo] at hq
  split_ifs at hq
  exact H n q hq

theorem total_single (hF : ∀ h, F (Bead.of 2 h) = ess (len 2 s) h) {h : HField} (H : SameLen h) :
    total F (plainBeads 2 (RawChain.single h)) = len 2 s h := by
  rw [total_same hF fun n q hq => by obtain ⟨-, rfl⟩ := S13C0.single_eq hq; exact H]
  unfold chainLen RawChain.single
  rw [tsum_eq_single 0 (by intro n hn; simp [hn])]; simp

end CriticalFK.P435
