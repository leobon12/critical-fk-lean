import CriticalFK.P221PunctRim
import CriticalFK.P221FanInput
import CriticalFK.P211Fixed
import CriticalFK.P38ConformalCells
import CriticalFK.P38PlaneCoupling
import CriticalFK.P212Conf
import CriticalFK.S10Checks

/-! Half-cells of both signs accumulate at each interior point of the
half-layer and reach the rim. The disc case comes from the fan; the property
is then carried by conformal maps to every Dirichlet window. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P738
open S10

/-- Cells of mean `c ± gap` near each interior point of the layer reach the rim. -/
def Touch (V : Window) (A : Layer) (c : ℝ) : Prop :=
  ∀ (b : Bool) (z : ℂ), z ∈ points V → z ∈ A.trace → ∀ O : Set ℂ, IsOpen O → z ∈ O →
    ∃ i, CellIndex V A i ∧ A.label i = c + P211.sg b * heightGap ∧
      (O ∩ points (cell V A i)).Nonempty ∧ ¬ closure (points (cell V A i)) ⊆ points V

/-- The same on the countable basis. -/
def TouchB (V : Window) (A : Layer) (c : ℝ) : Prop :=
  ∀ (b : Bool) (n : ℕ), points (P201.bl n) ⊆ points V → P211.Hit A n →
    ∃ i, CellIndex V A i ∧ A.label i = c + P211.sg b * heightGap ∧
      (∃ m, rationalPoint m ∈ points (cell V A i) ∧ rationalPoint m ∈ points (P201.bl n)) ∧
      ¬ closure (points (cell V A i)) ⊆ points V

theorem touchB_iff {V : Window} {A : Layer} {c : ℝ} : TouchB V A c ↔ Touch V A c := by
  constructor
  · intro h b z hz hA O hO hzO
    obtain ⟨n, hn, hs⟩ := P201.exists_bl (hO.inter V.isOpen) (z := z) ⟨hzO, hz⟩
    obtain ⟨i, hi, hl, ⟨m, hm, hmn⟩, hc⟩ := h b n (fun w hw => (hs hw).2) ⟨z, hA, hn⟩
    exact ⟨i, hi, hl, ⟨_, (hs hmn).1, hm⟩, hc⟩
  · rintro h b n hs ⟨z, hA, hz⟩
    obtain ⟨i, hi, hl, hne, hc⟩ := h b z (hs hz) hA _ (P201.bl n).isOpen hz
    obtain ⟨m, hm⟩ := P211.exists_rat_mem ((P201.bl n).isOpen.inter (cell V A i).isOpen) hne
    exact ⟨i, hi, hl, ⟨m, hm.2, hm.1⟩, hc⟩

theorem touch_of_link {V : Window} {m : ℝ} {k : Fld V} (h : P211.Link (rootNode V m k)) :
    Touch V (halfLayer V m k) (m * heightGap) := by
  rw [← touchB_iff]
  intro b n hs hn
  obtain ⟨i, k', l, hi, hm, hq, _, hk, _⟩ := h b n hs hn
  refine ⟨i, hi, ?_, hq, fun hc => hk ((closure_mono inter_subset_left).trans hc)⟩
  have hm' : (halfLayer V m k).label i / heightGap = m + P211.sg b := hm
  rw [div_eq_iff heightGap_pos.ne'] at hm'
  rw [hm']; ring

/-- Transport by a map `g` of `W` onto `V` or onto `V` without a point. The
compact set `Q` controls the part of `W` near infinity. -/
theorem Touch.transport {V W V0 : Window} {f g : ℂ → ℂ} {A B : Layer} {c : ℝ}
    (hA : Touch V A c) (h0 : points V0 ⊆ points V)
    (hf : ContinuousOn f (points V0)) (hg : ContinuousOn g (points W))
    (hfm : MapsTo f (points V0) (points W)) (hgm : MapsTo g (points W) (points V0))
    (hfg : ∀ w ∈ points W, f (g w) = w) (hgf : ∀ z ∈ points V0, g (f z) = z)
    (hcc : ∀ C : Set ℂ, IsOpen C → IsPreconnected C → C ⊆ points V → IsPreconnected (C ∩ points V0))
    (htr : ∀ w ∈ points W, w ∈ B.trace ↔ g w ∈ A.trace)
    (hmean : ∀ w ∈ points W, w ∉ B.trace → layerMean W B w = layerMean V A (g w))
    {Q : Set ℂ} (hQ : IsClosed Q) (hQV : Q ⊆ points V) (hQ0 : points V \ points V0 ⊆ Q)
    (hinf : ∃ R : ℝ, ∀ w ∈ points W, R < ‖w‖ → g w ∈ Q) : Touch W B c := by
  intro b w hw hwB O hO hwO
  have hgw := hgm hw
  have ho : IsOpen (points V0 ∩ f ⁻¹' O) := hf.isOpen_inter_preimage V0.isOpen hO
  obtain ⟨i, hi, hl, ⟨x, ⟨hx0, hxO⟩, hxi⟩, hc⟩ := hA b (g w) (h0 hgw) ((htr w hw).mp hwB) _ ho
    ⟨hgw, by rw [mem_preimage, hfg w hw]; exact hwO⟩
  have hsub := P214.cell_subset V A i
  have hyW := hfm hx0
  have hyB : f x ∉ B.trace := fun h => (hsub hxi).2 (by
    have := (htr _ hyW).mp h
    rwa [hgf x hx0] at this)
  have himg : ∀ z ∈ points (cell V A i) ∩ points V0, f z ∈ points W \ B.trace := fun z hz =>
    ⟨hfm hz.2, fun h => (hsub hz.1).2 (by
      have := (htr _ (hfm hz.2)).mp h
      rwa [hgf z hz.2] at this)⟩
  obtain ⟨j, hj, hEj⟩ := P211.conn_in_cell (E := f '' (points (cell V A i) ∩ points V0))
    ⟨_, x, ⟨hxi, hx0⟩, rfl⟩
    ((hcc _ (cell V A i).isOpen (P211.cell_preconn _ _ _) (hsub.trans sdiff_subset)).image f
      (hf.mono inter_subset_right)) (by rintro _ ⟨z, hz, rfl⟩; exact himg z hz)
  have hxj : f x ∈ points (cell W B j) := hEj ⟨x, ⟨hxi, hx0⟩, rfl⟩
  refine ⟨j, hj, ?_, ⟨f x, hxO, hxj⟩, fun hK => hc ?_⟩
  · have h1 := hmean _ hyW hyB
    rw [P202.layerMean_of_mem hxj, hgf x hx0, P202.layerMean_of_mem hxi] at h1
    rw [h1, hl]
  · obtain ⟨R, hR⟩ := hinf
    set K : Set ℂ := closure (points (cell W B j)) ∩ closedBall 0 R
    have hKc : IsCompact K := (isCompact_closedBall _ _).inter_left isClosed_closure
    have hKW : K ⊆ points W := inter_subset_left.trans hK
    have hcl : IsClosed (Q ∪ g '' K) := hQ.union (hKc.image_of_continuousOn (hg.mono hKW)).isClosed
    refine (closure_minimal (fun z hz => ?_) hcl).trans (union_subset hQV ?_)
    · by_cases hz0 : z ∈ points V0
      · have h1 : f z ∈ points (cell W B j) := hEj ⟨z, ⟨hz, hz0⟩, rfl⟩
        rw [← hgf z hz0]
        by_cases hn : ‖f z‖ ≤ R
        · exact Or.inr ⟨f z, ⟨subset_closure h1, by simpa using hn⟩, rfl⟩
        · exact Or.inl (hR _ (hfm hz0) (not_le.mp hn))
      · exact Or.inl (hQ0 ⟨(hsub hz).1, hz0⟩)
    · rintro _ ⟨u, hu, rfl⟩
      exact h0 (hgm (hKW hu))

theorem mean_of_agree {V : Window} {A B : Layer} (ht : A.trace = B.trace)
    (hl : ∀ n, CellIndex V A n → A.label n = B.label n) (z : ℂ) :
    layerMean V A z = layerMean V B z := by
  have hc : ∀ n, cell V A n = cell V B n := P201.cell_congr' ht
  by_cases h : ∃ n, z ∈ points (cell V A n)
  · obtain ⟨n, hn⟩ := h
    rw [P202.layerMean_of_mem hn, P202.layerMean_of_mem (hc n ▸ hn),
      hl n (P202.index_of_mem hn)]
  · have h' : ¬ ∃ n, z ∈ points (cell V B n) := by simpa only [← hc] using h
    simp only [layerMean, h, h', ite_false]

theorem touch_disc (m : ℝ) : ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap),
    Touch dWin (halfLayer dWin m k) (m * heightGap) :=
  (P211.ae_fan P221.L6_5_closed round_isJordanWindow m).mono fun _ h => touch_of_link h.2

/-- Bounded windows, by the Riemann map. -/
theorem touch_bounded {V : Window} (hV : P25.BoundedDisk V) (m : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => m * heightGap), Touch V (halfLayer V m k) (m * heightGap) := by
  have hg := heightGap_pos
  have hD := P212.isDirichlet_of_jordan round_isJordanWindow
  have hd : P25.BoundedDisk dWin := P201.bounded_disk hD round_isJordanWindow.2
  obtain ⟨F, hF⟩ := hV.1
  have hF' : IsUniformization F (onSphere dWin) (onSphere V) := by
    rw [onSphere_dWin]; exact hF
  have hc := P38.conformal_localCoord hF'
  have hi := SupercriticalConformalCovariance.Reversal.inverse_conformal hc
  set f := localCoord F
  set g := Function.invFunOn f (points dWin)
  have hgm : ∀ w ∈ points V, g w ∈ points dWin ∧ f (g w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (hc.2.surjOn hw), Function.invFunOn_eq (hc.2.surjOn hw)⟩
  have hgf : ∀ z ∈ points dWin, g (f z) = z := fun z hz => hc.2.injOn.leftInvOn_invFunOn hz
  have hlaw := P38.gff_map_distPullback_const (P202.admissible_of_dirichlet hD)
    (P202.admissible_of_dirichlet (Or.inl hV)) hc (m * heightGap)
  have h1 := touch_disc m
  rw [← hlaw] at h1
  filter_upwards [ae_of_ae_map (P212.measurable_pull hc).aemeasurable h1,
    P38.s43_twoValued_conformal_plane P201.U6_1a_new hd hV hc (m * heightGap) heightGap heightGap
      hg hg (by linarith)] with k hk he
  change Touch dWin (halfLayer dWin m
    (SupercriticalConformalCovariance.ZBConformal.distPullback hc k)) _ at hk
  obtain ⟨R, hR⟩ := hV.2.subset_closedBall 0
  refine Touch.transport (f := f) (g := g) (V0 := dWin) (Q := ∅) hk Subset.rfl
    hc.1.continuousOn hi.1.continuousOn hc.2.mapsTo (fun w hw => (hgm w hw).1)
    (fun w hw => (hgm w hw).2) hgf
    (fun C _ hC hs => by rwa [inter_eq_left.mpr hs]) (fun w hw => ?_) (fun w hw hwB => ?_)
    isClosed_empty (empty_subset _) (by simp)
    ⟨R, fun w hw hn => absurd (by simpa using hR hw) (not_le.mpr hn)⟩
  · change _ ↔ g w ∈ (twoValued _ _ _ _ _).trace
    rw [he.1, P38.conformalPullLayer_mem_trace hc _ (hgm w hw).1, (hgm w hw).2]
    rfl
  · change _ = layerMean dWin (twoValued _ _ _ _ _) (g w)
    rw [← mean_of_agree he.1.symm (fun n hn => (he.2 n hn).symm),
      P38.conformalPullLayer_mean hc _ (hgm w hw).1, (hgm w hw).2]
    rfl

/-- **Every Dirichlet window**, exterior ones included. -/
theorem touch_ae {V : Window} (hV : IsDirichletDomain V) (m : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => m * heightGap), Touch V (halfLayer V m k) (m * heightGap) := by
  have hg := heightGap_pos
  rcases hV with hV | hV
  · exact touch_bounded hV m
  obtain ⟨D, q, f, g, P⟩ := P201.exists_punct hV
  obtain ⟨E, hE, hEk⟩ := P201.exists_inv P (m * heightGap)
  have hF := P201.U6_1a_new.1.1 D (Or.inl P.dir) (m * heightGap) heightGap heightGap hg hg
    (by linarith)
  have hX := P201.ex_map P (Or.inr hV) hE hEk hg hg hF
  have heq := P201.maps_agree (P201.U6_1a_new.2.1 V (Or.inr hV) (m * heightGap)
    heightGap heightGap hg hg (by linarith)).2 hX
  filter_upwards [heq, P201.pull_ae P (Or.inr hV) hE hEk (touch_bounded P.dir m)] with h he hh
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen.mem_nhds P.qD)
  have hinf := P.inf'.eventually (closedBall_mem_nhds q hr)
  rw [← comap_norm_atTop] at hinf
  obtain ⟨R, hR⟩ := (eventually_atTop.mp (eventually_comap.mp hinf))
  refine Touch.transport (f := f) (g := g) (V0 := P201.pn D q) (Q := closedBall q r) hh
    (P201.pn_le D q) P.hf.1.continuousOn P.hg.1.continuousOn P.hf.2.mapsTo P.hg.2.mapsTo
    P.fg P.gf (fun C hC hc hs => ?_) (fun w hw => ?_) (fun w hw hwB => ?_)
    isClosed_closedBall hrD ?_ ⟨R, fun w _ hn => hR _ hn.le w rfl⟩
  · have he' : C ∩ points (P201.pn D q) = C \ {q} := by
      ext z; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs h.1, h.2⟩⟩
    rw [he']
    exact P201.conn_punct hC hc q
  · change w ∈ (twoValued _ _ _ _ _).trace ↔ _
    rw [← he.1]
    exact P201.tr_mem P.toU hw
  · change layerMean V (twoValued _ _ _ _ _) w = _
    rw [← mean_of_agree he.1 he.2]
    exact P201.tr_mean P.toU hw
  · rintro z ⟨hz, hz0⟩
    have : z = q := by_contra fun h => hz0 ⟨hz, h⟩
    exact this ▸ mem_closedBall_self hr.le

#print axioms touch_ae

end CriticalFK.P738
