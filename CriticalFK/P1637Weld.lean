import CriticalFK.P1637Defs
import CriticalFK.P660Sequence

/-! P1637: two welds of the same pair of disks differ by a homeomorphism of the sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Two continuous surjections with the same fibres differ by a homeomorphism. -/
theorem homeo_of_fibres {A B C : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [T2Space B]
    [TopologicalSpace C] [T2Space C] {f : A → B} {g : A → C} (hf : Continuous f) (hg : Continuous g)
    (sf : Function.Surjective f) (sg : Function.Surjective g) (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ H : B ≃ₜ C, ∀ a, H (f a) = g a := by
  have qf : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf sf
  have hB : CompactSpace B := ⟨by rw [← sf.range_eq]; exact isCompact_range hf⟩
  let k : B → C := fun b => g (Function.surjInv sf b)
  have hk : ∀ a, k (f a) = g a := fun a => (h _ _).1 (Function.surjInv_eq sf (f a))
  have kc : Continuous k := qf.continuous_iff.2 (by
    have : k ∘ f = g := funext hk
    rw [this]; exact hg)
  have kb : Function.Bijective k := by
    constructor
    · intro b c hbc
      obtain ⟨a, rfl⟩ := sf b
      obtain ⟨a', rfl⟩ := sf c
      rw [hk, hk] at hbc
      exact (h _ _).2 hbc
    · intro c
      obtain ⟨a, rfl⟩ := sg c
      exact ⟨f a, hk a⟩
  exact ⟨kc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k kb), hk⟩

theorem rooted_regular {Φ : FanSpace T Z} (h0 : Φ.start = none) {z : Z} (h : RegularDisk (T.disk (Φ.node z []))) :
    RegularDisk (Φ.rooted z []) := by
  rw [P660.rooted_eq h0]; exact P495.rerootDisk_regular h _

theorem label_onto {y : LoopDisk} (hy : RegularDisk y) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ∃ t, y.label t = z := by
  obtain ⟨t, -, h⟩ := P485.label_surj' one_pos hy.2.1 (mem_sphere_zero_iff_norm.1 hy.1) true z hz
  exact ⟨t, h⟩

theorem ext_apply (e : S08.SphereClosureMap) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    S08.closureExtension e w = e ⟨w, hw⟩ := by
  unfold S08.closureExtension; exact dite_eq_left hw

/-- The points which are glued do not depend on the weld. -/
theorem weld_fibre {Φ : FanSpace T Z} (h0 : Φ.start = none) {q : ℝ × (Bool → Z)} (hd : ∀ side, RegularDisk (rootDisk Φ q side))
    {e e' : Bool → S08.SphereClosureMap} (h : Welded Φ q e) (h' : Welded Φ q e') {u v : S07.ClosedDisk}
    (huv : e false u = e true v) : e' false u = e' true v := by
  obtain ⟨-, a2, -, a4, a5⟩ := id h
  have hu : u.1 ∈ Metric.sphere (0 : ℂ) 1 := by
    have h1 : e false u ∈ range (e false) ∩ range (e true) := ⟨mem_range_self u, huv ▸ mem_range_self v⟩
    rw [a4] at h1
    obtain ⟨w, hw, h2⟩ := h1
    rw [ext_apply _ (Metric.sphere_subset_closedBall hw)] at h2
    rw [← h.1 h2]; exact hw
  have r0 := rooted_regular h0 (hd false)
  have r1 := rooted_regular h0 (hd true)
  obtain ⟨t, ht⟩ := label_onto r0 hu
  have hm : ((Φ.rooted (q.2 true) []).label (-t)) ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (P660.label_norm r1 _).le
  have key : ∀ {d : Bool → S08.SphereClosureMap}, Welded Φ q d → d false u = d true ⟨_, hm⟩ := fun {d} hd => by
    have h1 := hd.2.2.2.2 t
    rw [ht, ext_apply _ (Metric.sphere_subset_closedBall hu), ext_apply _ hm] at h1
    exact h1
  have hv : v = ⟨_, hm⟩ := a2 (huv.symm.trans (key h))
  rw [hv]; exact key h'

theorem weld_homeo {Φ : FanSpace T Z} (h0 : Φ.start = none) {q : ℝ × (Bool → Z)} (hd : ∀ side, RegularDisk (rootDisk Φ q side))
    {e e' : Bool → S08.SphereClosureMap} (h : Welded Φ q e) (h' : Welded Φ q e') :
    ∃ H : ST1.Sphere ≃ₜ ST1.Sphere, ∀ side w, H (e side w) = e' side w := by
  have onto : ∀ {d : Bool → S08.SphereClosureMap}, Welded Φ q d →
      Function.Surjective (Sum.elim (d false) (d true)) := fun {d} hd z => by
    have : z ∈ range (d false) ∪ range (d true) := hd.2.2.1 ▸ mem_univ z
    rcases this with ⟨w, hw⟩ | ⟨w, hw⟩
    exacts [⟨.inl w, hw⟩, ⟨.inr w, hw⟩]
  obtain ⟨H, hH⟩ := homeo_of_fibres (f := Sum.elim (e false) (e true)) (g := Sum.elim (e' false) (e' true))
    ((e false).continuous.sumElim (e true).continuous) ((e' false).continuous.sumElim (e' true).continuous) (onto h) (onto h')
    (by
      rintro (a | a) (b | b)
      · exact h.1.eq_iff.trans h'.1.eq_iff.symm
      · exact ⟨weld_fibre h0 hd h h', weld_fibre h0 hd h' h⟩
      · exact ⟨fun k => (weld_fibre h0 hd h h' k.symm).symm, fun k => (weld_fibre h0 hd h' h k.symm).symm⟩
      · exact h.2.1.eq_iff.trans h'.2.1.eq_iff.symm)
  refine ⟨H, fun side w => ?_⟩
  cases side
  exacts [hH (.inl w), hH (.inr w)]

end CriticalFK.P1637
#print axioms CriticalFK.P1637.weld_homeo
