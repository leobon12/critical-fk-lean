import CriticalFK.P1818Chart
import CriticalFK.P1818Disk
import CriticalFK.P1758Lists
import CriticalFK.P1758Plan
import CriticalFK.P783Sides

/-! P1818: **one Borel function reads the length of a loop inside the ring from the field in the ring**, at all places and scales
(`P1758.Gap3`). The reader is explicit: the total critical length of the inside of the loop in its Riemann chart, of which only the
part near the circle is used; the chart maps this part into the ring. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1818
open InteractingSLE.WangWu
open CriticalFK.P1602 (protoWindow)
open CriticalFK.P1758 (seen similar)
open S08

theorem conf_move (z : ℂ) {a : ℂ} (ha : a ≠ 0) : Conf (fun w : ℂ => z + a * w) ⊤ ⊤ :=
  ⟨by fun_prop, fun u _ v _ h => mul_left_cancel₀ ha (add_left_cancel h), fun _ _ => trivial⟩

theorem move_eq (z : ℂ) {a : ℂ} (ha : a ≠ 0) (k : Fld ⊤) :
    chg 2 ⊤ (fun w => z + a * w) k = shift (S03F1.comp ⊤ (fun w => z + a * w) k) (2 * Real.log ‖a‖) := by
  rw [S03S2.chg_eq 2 (conf_move z ha)]
  have hq : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have : corr 2 (fun w : ℂ => z + a * w) = fun _ => 2 * Real.log ‖a‖ := by
    funext w
    have h := (((hasDerivAt_id w).const_mul a).const_add z).deriv
    rw [mul_one] at h
    rw [corr, hq]
    exact congrArg (fun t : ℂ => 2 * Real.log ‖t‖) h
  rw [this]; rfl

/-- The field seen in the new place is the field in the chart w ↦ z + r w, with the constant X.2 + τ. -/
theorem seen_eq (z : ℂ) {r : ℝ} (hr : 0 < r) (τ : ℝ) (X : P1758.Place) :
    seen z r τ X = chg 2 ⊤ (fun w => z + (r : ℂ) * w) (shift (ST2.localField 2 X.1.1.1) (X.2 + τ)) := by
  have ha : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold P1758.seen
  rw [move_eq z ha, ← S04C3.shift_shift _ X.2 τ, P53.comp_shift (conf_move z ha) (shift _ X.2) τ,
    S04C3.shift_shift, add_comm τ]

/-- The reader is right for each good chart. -/
theorem value_at {s : ST2.State} {η : ST3.Loop} (hc : Cuts (s,η)) (hs : η.IsSimple) {z : ℂ} {r : ℝ} (hr : 0 < r) (τ h : ℝ)
    (Γ : ST3.LoopCollection) (ht : η.trace ⊆ similar z r hr '' onSphere protoWindow) {n m : ℕ}
    (hok : Ok n m (η.map (similar z r hr).symm)) :
    ENNReal.ofReal (S04.boundaryScale 2) *
      readAt n m (restrictField protoWindow (seen z r τ ((s,Γ),h)),η.map (similar z r hr).symm) =
      ENNReal.ofReal (Real.exp τ * (Real.exp h * S09.intrinsicLength s η)) := by
  set S := similar z r hr with hS
  set l := η.map S.symm with hl
  have ha : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hSi : S OnePoint.infty = OnePoint.infty := P38.affineSphere_infty _ _ _
  have hSs : ∀ w : ℂ, S (pt w) = pt (z + (r : ℂ) * w) := fun w => by
    rw [add_comm]; exact P38.affineSphere_some _ _ _ w
  have hls : l.IsSimple := P38.loop_map_simple _ hs
  have hlt : l.trace ⊆ onSphere protoWindow := by
    rw [hl, P38.loop_map_trace]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := ht hq
    rwa [S.symm_apply_apply]
  have hli : (OnePoint.infty : ST3.Sphere) ∉ l.trace := fun h => by
    obtain ⟨w, -, hw⟩ := hlt h; exact OnePoint.coe_ne_infty w hw
  have hJ := P39.planeTrace_jordan hls hli
  obtain ⟨h1, -, -⟩ := P39.interiorMap_spec hJ hok.1
  change SupercriticalConformalCovariance.IsConformalBijection (rm n l) _ _ at h1
  -- the side of the loop
  have hside : sideDomain η false = S '' sideDomain l false := by
    have h2 := (P783.moved_sides hls hli S (b := true) (by
      rw [show S.symm OnePoint.infty = OnePoint.infty from S.symm_apply_eq.2 hSi.symm]
      exact mem_connectedComponentIn hli)).2
    rwa [hl, P1758.map_symm_map] at h2
  -- the chart of the inside
  let ρ : ℂ → ℂ := fun w => z + (r : ℂ) * rm n l (S04.cayley w)
  have hb : ∀ w ∈ points hWin, S04.cayley w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => mem_ball_zero_iff.2 (cayley_lt hw)
  have cr : Conf (fun w => rm n l (S04.cayley w)) hWin ⊤ :=
    ⟨h1.1.comp P189.conf_cayley.diff hb, h1.2.injOn.comp P189.conf_cayley.inj hb, fun _ _ => trivial⟩
  have cρ : Conf ρ hWin ⊤ := (conf_move z ha).comp cr
  have hρ : (fun w => pt (ρ w)) '' points hWin = sideDomain η false := by
    rw [hside, show sideDomain l false = ST3.loopInterior l from rfl, ← P39.inside_eq_loopInterior hls hli, ← h1.2.image_eq,
      image_image, image_image]
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hb w hw, hSs _⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ points dWin := by rwa [P189.points_disk]
      refine ⟨S04.uncayley v, P189.conf_uncayley.maps hv', ?_⟩
      change pt (z + (r : ℂ) * rm n l (S04.cayley (S04.uncayley v))) = S (pt (rm n l v))
      rw [P189.cayley_uncayley hv', hSs]
  have key := (hc.value cρ hρ (edge_le m) (edge_flat m) (h + τ)).2
  have e1 : chg 2 (edgeWin m) (chart n m l) (restrictField protoWindow (seen z r τ ((s,Γ),h))) =
      chg 2 (edgeWin m) ρ (shift (ST2.localField 2 s.1) (h + τ)) := by
    have c1 := chart_conf n m l
    rw [P189.chg_rest (le_top : protoWindow ≤ ⊤) c1, seen_eq z hr τ, chg_comp 2 (conf_move z ha) ⟨c1.diff, c1.inj, fun _ _ => trivial⟩]
    refine S03S2.chg_congr' 2 (fun w _ => ?_) _
    show z + (r : ℂ) * chart n m l w = z + (r : ℂ) * rm n l (S04.cayley w)
    rw [chart, ite_eq_left hok]
  unfold readAt
  dsimp only
  rw [e1, key, Real.exp_add]
  congr 1; ring

/-- **One Borel function reads the length of a loop inside the ring from the field in the ring.** -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1758.Gap3 := by
  obtain ⟨Λ, mΛ, hΛ⟩ := exists_reader
  refine ⟨Λ, mΛ, fun ℓ hℓ z r τ hr _ => ?_⟩
  have hsim : ∀ᵐ T ∂P701.sphereLoops, T.2.IsSimpleDisjoint := Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1
  have hall := (hℓ.eq.and (hsim.and (all_cuts h9)))
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P701.sphereLoops) (ν := gaussianReal 0 1)).ae hall]
    with X hX i ht
  obtain ⟨⟨s, Γ⟩, h⟩ := X
  obtain ⟨h1, h2, h3⟩ := hX
  have hs := h2.1 i
  rw [h1 i]
  have hpos : 0 < S09.intrinsicLength s (ST3.occurrenceLoop i) := by
    obtain ⟨b, p, e, a1, a2, -⟩ := h3 i
    rw [P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ a1 a2]; exact a1.1
  refine hΛ _ _ _ (P38.loop_map_simple _ hs) ?_ (by positivity) fun n m hok => value_at (h3 i) hs hr τ h Γ ht hok
  rw [P38.loop_map_trace]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, rfl⟩ := ht hq
  rwa [Homeomorph.symm_apply_apply]

end CriticalFK.P1818
#print axioms CriticalFK.P1818.Gap3_of
