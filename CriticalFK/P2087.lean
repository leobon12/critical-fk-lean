import CriticalFK.P1990Plan
import CriticalFK.P1896Copies
import CriticalFK.P1860Nice
import CriticalFK.P1992

/-! P2087: **few callers cross** (`P1990.Gap5`). A caller outside O with length of its rim in V meets V and has diameter at least the distance of V from the
complement of O (`far`, `meets`); only finitely many callers near V are so large (`P1896.large_finite`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2087
open I01 P1622 P598 P1990 K13 S11

/-- Sets which meet V and whose closure is not inside O are not small. -/
theorem far {V O : Set ℂ} (hV : IsCompact (closure V)) (hO : IsOpen O) (h : closure V ⊆ O) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ D : Set ℂ, (D ∩ V).Nonempty → ¬closure D ⊆ O → ε ≤ Metric.ediam D := by
  obtain ⟨δ,h0,h1⟩ := hV.exists_thickening_subset_open hO h
  refine ⟨ENNReal.ofReal δ,ENNReal.ofReal_pos.2 h0,fun D ⟨x,hx,hxV⟩ hD => not_lt.1 fun hlt => hD fun y hy => h1 ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨x,subset_closure hxV,?_⟩
  have h2 : edist y x < ENNReal.ofReal δ := (Metric.edist_le_ediam_of_mem hy (subset_closure hx)).trans_lt (by rwa [Metric.ediam_closure])
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff h0] at h2

/-- A caller with length of its rim in V meets V. -/
theorem meets {e : Base} {k : ℕ} (hv : ValidQuantumChart K13.depth (K13.alone (withBase e)).1 0 k) (hd : P223.GoodDisk (quantum (withBase e) k).disk) {V : Window}
    (h : lengthOn e k (onSphere V) ≠ 0) : (points (P598.caller (withBase e) k).node.domain ∩ points V).Nonempty := by
  let Q := quantum (withBase e) k
  have hc : Continuous Q.embed := Q.continuous_embed
  have oV : IsOpen (onSphere V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen
  obtain ⟨s,-,hs⟩ := hd.circle
  have h1 : rim (withBase e) k (Q.embed ⁻¹' onSphere V) ≠ 0 := by
    unfold lengthOn at h; rwa [Measure.map_apply hc.measurable oV.measurableSet] at h
  obtain ⟨z,hz,hzV⟩ : (S04.boundaryCircle ∩ Q.embed ⁻¹' onSphere V).Nonempty := by
    by_contra hn
    exact h1 (measure_mono_null (fun z hz hz' => hn ⟨z,hz',hz⟩) hs.1)
  have hz1 : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact le_of_eq hz
  obtain ⟨w,hwV,hw⟩ := mem_closure_iff.1 hz1 _ (oV.preimage hc) hzV
  obtain ⟨⟨R,hR,hu⟩,-,-⟩ := hv
  obtain ⟨v,hvV,hve⟩ := hwV
  refine ⟨v,?_,hvV⟩
  have h2 : Q.embed w ∈ R := by rw [← P223.embed_image hu]; exact mem_image_of_mem _ hw
  have h3 : v ∈ pt ⁻¹' R := by show pt v ∈ R; rw [show pt v = Q.embed w from hve]; exact h2
  rw [hR] at h3; exact h3

/-- What is used of one base. -/
structure Tame (e : Base) : Prop where
  good : P1896.Good e.1
  fair : P231.Fair e.1
  rooted : P1896.Rooted e.1 e.2.2.1
  charts : ∀ n, Met (withBase e) n → ValidQuantumChart K13.depth (K13.alone (withBase e)).1 0 n
  disks : ∀ n, Met (withBase e) n → P223.GoodDisk (quantum (withBase e) n).disk

theorem Tame.few {e : Base} (h : Tame e) {V O : Window} (hV : Inside V O) :
    {k | Met (withBase e) k ∧ ¬InternalCaller (P598.caller (withBase e) k) (points O) ∧ lengthOn e k (onSphere V) ≠ 0}.Finite := by
  obtain ⟨ε,h0,h1⟩ := far hV.1 O.isOpen hV.2
  refine (P1896.large_finite (d := K13.depth) (b := (K13.alone (withBase e)).1) (s := 0) P598.depth_spec h.good h.fair h.rooted
    (hV.1.isBounded.subset subset_closure) h0).subset fun k ⟨a,b,c⟩ => ?_
  have hm := meets (h.charts k a) (h.disks k a) c
  exact ⟨a.1,hm,h1 _ hm b⟩

/-- Almost every base is tame, for surfaces of every kind. -/
theorem tame_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hm : S10.L6_8) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel K13.Input K13.Data} (hq : IsExploration q (inputLaw x)) : ∀ᵐ e ∂standLaw x q, Tame e.2 := by
  have := K13.surface_finite hx
  have := hq.markov
  have := joint_prob (q := q) hC h6 hx
  have hΛ := K13.surface_onSphere hx
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have h1 : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Tame r.2.1.1 := by
    filter_upwards [P1853.field_ae hC h6 (P1896.good_ae hC h6 hm) hΛ hq, P1853.field_ae hC h6 (P231.ae_fair P201.U6_1a_new h6.1 h6.2.1) hΛ hq, hq.shown,
      P1860.disks_ae hq] with r a b c d
    obtain ⟨R,r1,r2,-⟩ := c.central
    exact ⟨a,b,⟨R,r1,r2⟩,c.charts,d⟩
  exact P192.ae_map_push stand_measurable (P := fun e : Stand => Tame e.2) (P1992.lower hF hx hq (p := fun r => Tame r.2.1.1) h1)

/-- **Few callers cross.** -/
theorem Gap5_of (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hm : S10.L6_8) : P1990.Gap5 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q hq V O hV
  exact (tame_ae hC h6 hm hx.1 hq).mono fun e he => he.few hV

end CriticalFK.P2087
#print axioms CriticalFK.P2087.Gap5_of
