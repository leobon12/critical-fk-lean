import CriticalFK.P227ExtraAe
import CriticalFK.P227SameInside
import CriticalFK.P223Geometry

/-! P2074, the part about one sample: P6.13 for two paths in all rational windows gives it in all windows. `SameInside` passes to smaller windows
(`same_smaller`), and a portion with room in X has a compact trace, so it lies in a rational window inside X. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P2074
open S11 P223 P227

/-- A pulled field on a smaller window. -/
theorem pull_small {U V W : Window} (hWV : W ≤ V) {f : ℂ → ℂ} (hf : Conf f V U) {g : ℂ → ℝ} {h : Fld U} {k : Fld V}
    (hk : PullAdd f g h k) : PullAdd f g h (restrictField W k) := by
  intro φ
  obtain ⟨ψ, h1, h2, h3⟩ := hk (asTest V φ)
  have e : ∀ z, asTest V φ z = φ z := S03F1.asTest_apply hWV φ
  have hφ : tsupport φ ⊆ points W := φ.tsupport_subset
  refine ⟨ψ, ?_, fun z hz => (h2 z (hWV hz)).trans (e z), ?_⟩
  · have hc : IsCompact (f '' tsupport φ) := φ.hasCompactSupport.isCompact.image_of_continuousOn (hf.diff.continuousOn.mono (hφ.trans hWV))
    refine (closure_minimal (fun w hw => ?_) hc.isClosed).trans (image_mono hφ)
    obtain ⟨z, hz, rfl⟩ := h1 (subset_tsupport _ hw)
    refine ⟨z, subset_tsupport _ ?_, rfl⟩
    show φ z ≠ 0
    rw [← e z, ← h2 z hz]
    exact mul_ne_zero hw (pow_ne_zero _ (norm_ne_zero_iff.2 (hf.deriv_ne hz)))
  · rw [S03F1.restrict_eval hWV, h3]
    simp only [e]

/-- The two callers agree in every smaller window. -/
theorem same_smaller {V W : Window} (hWV : W ≤ V) {a b : PathData} {D₁ D₂ : Window} (h₁ : Fits a.1 D₁) (h₂ : Fits b.1 D₂) {h k : Fld dWin}
    (H : SameInside V a b h k) : SameInside W a b h k := by
  have hs : onSphere W ⊆ onSphere V := image_mono hWV
  have reg : ∀ {q : QuantumChart} {D : Window}, Fits q D → points D = pt ⁻¹' (q.embed '' IGBlueprint.D) := fun {q D} hq => by
    obtain ⟨⟨R, hR, hu⟩, -⟩ := hq
    rw [← hR, embed_image hu]
  have hO : points D₁ ∩ points V = points D₂ ∩ points V := by
    rw [reg h₁, reg h₂]
    ext z
    have h1 := Set.ext_iff.1 H.1 (pt z)
    exact ⟨fun hz => ⟨(h1.1 ⟨hz.1, mem_image_of_mem _ hz.2⟩).1, hz.2⟩, fun hz => ⟨(h1.2 ⟨hz.1, mem_image_of_mem _ hz.2⟩).1, hz.2⟩⟩
  refine ⟨?_, ?_⟩
  · ext p
    have h1 := Set.ext_iff.1 H.1 p
    exact ⟨fun hp => ⟨(h1.1 ⟨hp.1, hs hp.2⟩).1, hp.2⟩, fun hp => ⟨(h1.2 ⟨hp.1, hs hp.2⟩).1, hp.2⟩⟩
  · have hle : inV a.1 W ≤ inV a.1 V := fun z hz => by
      have hz : z ∈ points (inV a.1 W) := hz
      show z ∈ points (inV a.1 V)
      rw [points_inV] at hz ⊢
      exact ⟨hz.1, hs hz.2⟩
    have ht := transit_conf h₁ h₂ hO
    have hoff : offPole b.1 ≤ dWin := fun z hz => by
      have hz : z ∈ points (offPole b.1) := hz
      rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
    have := pull_small hle ⟨ht.diff, ht.inj, fun z hz => hoff (ht.maps hz)⟩ H.2
    have e := S03S2.rest_rest hle (inV_disk a.1 V) h
    unfold inV at this e
    rw [e] at this
    exact this

/-- **P6.13 in the rational windows gives P6.13 in all windows.** -/
theorem all_windows {a b : PathData} {D₁ D₂ : Window} (h₁ : Fits a.1 D₁) (h₂ : Fits b.1 D₂) {h k : Fld dWin}
    (H : ∀ l, SameInside (rwin l) a b h k → PMatch (rwin l) a b h k) (X : Window) (hX : SameInside X a b h k) : PMatch X a b h k := by
  rintro s t u v ⟨c1, c2, c3, c4, c5, c6, ⟨r1, r2⟩, ⟨r3, r4⟩, c⟩
  have hpre : ∀ {J : Set Sph}, J ⊆ onSphere X → IsCompact J → IsCompact (pt ⁻¹' J) := fun {J} hJ hc => by
    refine pt_emb.isInducing.isCompact_preimage' hc (hJ.trans (image_subset_range _ _))
  have hin : ∀ {J : Set Sph}, J ⊆ onSphere X → pt ⁻¹' J ⊆ points X := fun {J} hJ z hz => by
    obtain ⟨w, hw, e⟩ := hJ hz
    exact pt_emb.injective e ▸ hw
  obtain ⟨w, w1, w2, -⟩ := exists_valid ((hpre r1 r2).union (hpre r3 r4)) (union_subset (hin r1) (hin r3))
  have back : ∀ {J : Set Sph}, J ⊆ onSphere X → pt ⁻¹' J ⊆ points (rwin w.win) → J ⊆ onSphere (rwin w.win) := fun {J} hJ hw p hp => by
    obtain ⟨z, -, rfl⟩ := hJ hp
    exact mem_image_of_mem _ (hw hp)
  exact H w.win (same_smaller (subset_closure.trans w2) h₁ h₂ hX) s t u v
    ⟨c1, c2, c3, c4, c5, c6, ⟨back r1 (subset_union_left.trans w1), r2⟩, ⟨back r3 (subset_union_right.trans w1), r4⟩, c⟩

end CriticalFK.P2074
#print axioms CriticalFK.P2074.all_windows
