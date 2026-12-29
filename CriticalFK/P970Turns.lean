import CriticalFK.P970Outline
import CriticalFK.P470Tour
import CriticalFK.P471TourInterior

/-! Winding directions of matched tours in the common parent disk. The
fillings are nonempty and compact by the recorded tour itself; no almost-sure
regularity of the fields is needed. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P970
open S05 S44 P474
open P114 (Ma)

theorem mapped_filling {d : MarkedD} {g : Geometry} {J : HField}
    (hd : P112.Marks d) (hg : IsTour J g) {n : ℕ} {a b : ℝ≥0}
    (hn : Met J n) (T : Tours J g n a b) :
    IsOpen (Ma d '' filling J n) ∧ IsConnected (Ma d '' filling J n) ∧
      Bornology.IsBounded (Ma d '' filling J n) ∧
      frontier (Ma d '' filling J n) = parentTrace d g '' Icc a b := by
  have hc : ContinuousOn (Ma d) {z : ℂ | 0 ≤ z.im} :=
    fun z hz => (P114.ma_diff hd hz).continuousAt.continuousWithinAt
  have hs : closure (filling J n) ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal
      (fun z hz => show 0 ≤ z.im from (P471.filling_inside J n hz).le)
      (isClosed_le continuous_const Complex.continuous_im)
  have hK := P471.filling_compact hg T
  obtain ⟨ho, _, hf⟩ := P470.front_image (P471.filling_open J n) hK hs hc
    (P114.ma_inj hd)
  have hconn : IsConnected (filling J n) :=
    ⟨P471.filling_nonempty hn, P471.filling_connected J n⟩
  refine ⟨ho, hconn.image _ (hc.mono (subset_closure.trans hs)),
    (hK.image_of_continuousOn (hc.mono hs)).isBounded.subset
      (image_mono subset_closure), ?_⟩
  rw [hf]
  change Ma d '' ring J n = _
  rw [← T.onto, image_image]
  exact image_congr fun t _ => (P114.ma_trace hd hg.fine.gen.tame t).symm

theorem parent_winds {d : MarkedD} {g : Geometry} {J : HField}
    (hd : P112.Marks d) (hg : IsTour J g) {n : ℕ} {a b : ℝ≥0}
    (T : Tours J g n a b) {z : ℂ} (hz : z ∈ filling J n) :
    Winds (parentTrace d g) a b (Ma d z) (turn J n) := by
  have hzH := P471.filling_inside J n hz
  have hc : ContinuousOn (Ma d) {z : ℂ | 0 ≤ z.im} :=
    fun w hw => (P114.ma_diff hd hw).continuousAt.continuousWithinAt
  have hnb : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 z :=
    mem_of_superset (QuantumZipper.isOpen_H.mem_nhds hzH)
      fun w hw => show 0 ≤ w.im from hw.le
  have hder : deriv (Ma d) z ≠ 0 :=
    P470.deriv_ne QuantumZipper.isOpen_H
      (fun w hw => (P114.ma_diff hd hw.le).differentiableWithinAt)
      (P114.ma_bij hd).injOn hzH
  have W := P470.wind_map (convex_halfSpace_im_ge 0) hc hnb
    (P114.ma_diff hd hzH.le) hder
    (fun w hw e => P114.ma_inj hd hw (show 0 ≤ z.im from hzH.le) e) T.lt.le
    hg.full.1.continuousOn (fun t _ => hg.full.2 t) T.closed (T.winds z hz)
  exact P470.wind_congr
    (fun t _ => (P114.ma_trace hd hg.fine.gen.tame t).symm) W

theorem tourTurns_of : TourTurns := by
  intro d e g h J K s φ hp hg hh n m a b hb hn T hm T'
  have hsub : Icc a b ⊆ Icc 0 s :=
    fun t ht => ⟨zero_le, ht.2.trans hb⟩
  have hc := hp.cont.mono hsub
  have hmono := hp.mono.mono hsub
  have hi : φ '' Icc a b = Icc (φ a) (φ b) :=
    hc.image_Icc_of_monotoneOn T.lt.le hmono.monotoneOn
  obtain ⟨u1, u2, u3, u4⟩ := mapped_filling hp.marks hg hn T
  obtain ⟨v1, v2, v3, v4⟩ := mapped_filling hp.marks' hh hm T'
  have he : parentTrace e h '' Icc (φ a) (φ b) =
      parentTrace d g '' Icc a b := by
    rw [← hi, image_image]
    exact image_congr fun t ht => hp.trace t (ht.2.trans hb)
  have htrace := P103.parentTrace_continuous d hg.fine.gen.tame
  have hcl : parentTrace d g a = parentTrace d g b := by
    rw [P114.ma_trace hp.marks hg.fine.gen.tame,
      P114.ma_trace hp.marks hg.fine.gen.tame, T.closed]
  have hinj : InjOn (parentTrace d g) (Ico a b) := by
    intro t ht u hu heq
    apply T.once ht hu
    apply P114.ma_inj hp.marks (hg.full.2 t) (hg.full.2 u)
    simpa only [← P114.ma_trace hp.marks hg.fine.gen.tame] using heq
  have hfill := P470.same_inside T.lt htrace.continuousOn hcl hinj
    u1 u2 u3 u4 v1 v2 v3 (v4.trans he)
  obtain ⟨z', hz'⟩ := P471.filling_nonempty hm
  obtain ⟨z, hz, ez⟩ : Ma e z' ∈ Ma d '' filling J n := by
    rw [hfill]
    exact mem_image_of_mem _ hz'
  have W := parent_winds hp.marks hg T hz
  have W' := parent_winds hp.marks' hh T' hz'
  have Wt := P470.wind_time hc (fun t ht => hi ▸ mem_image_of_mem _ ht) W'
  have We := P470.wind_congr (fun t ht => hp.trace t (ht.2.trans hb)) Wt
  rw [← ez] at We
  exact P470.wind_unique T.lt.le W We

end CriticalFK.P970
