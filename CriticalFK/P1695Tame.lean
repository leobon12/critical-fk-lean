import CriticalFK.P1695TameSet
import CriticalFK.P1341Neutral

/-! P1695: almost every limit tree is in general position with the marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

theorem tame_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : Kind p) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2.1) ∈ tameSet := by
  obtain ⟨pp, mt, -⟩ := hp.basic
  have := P599.Cut.markLaw_sfinite
  have hN := hp.nice h1 h3
  have q1 := P1160.quiet_ae mt (hN.mono fun ω h A => (h A).good)
  have q2 : ∀ᵐ m ∂mosaicMarkLaw, ∀ lo hi : ℚ, ∀ k : ℕ, lo < hi → mosaicTime m (.mark lo hi k) ≠ 0 ∧ mosaicTime m (.mark lo hi k) ≠ 1 := by
    filter_upwards [P1179.marks_avoid_countable (S := {0, 1}) ((countable_singleton _).insert _)] with m hm lo hi k hl
    have := (hm lo hi k hl).2.2
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using this
  filter_upwards [q1, Measure.quasiMeasurePreserving_snd.ae q2, Measure.quasiMeasurePreserving_snd.ae P1341.marks_apart,
    Measure.quasiMeasurePreserving_fst.ae hN] with z z1 z2 z3 z4
  refine ⟨fun lo hi k hl => ⟨fun a => ?_, z2 lo hi k hl⟩, fun lo hi lo' hi' k k' h h' he => ?_⟩
  · have h5 := (z4 a).good.life_pos
    have h6 := z1 lo hi k hl a
    rw [val_eq] at h5
    unfold niceVal at h5 ⊢
    dsimp only at h5 ⊢
    cases hv : (p.limit z.1).tree a with
    | inl v => rw [hv] at h5; exact absurd h5 (lt_irrefl _)
    | inr v =>
      have := h6 v hv
      simp only [P1160.Bad, mem_ofPred_eq, not_or, not_not]
      exact this
  · have := z3 lo hi k lo' hi' k' h h' he
    injection this with a1 a2 a3
    exact ⟨a1, a2, a3⟩

end CriticalFK.P1695
#print axioms CriticalFK.P1695.tame_ae
