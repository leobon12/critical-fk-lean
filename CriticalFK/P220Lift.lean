import CriticalFK.P220Tree
import CriticalFK.P220Relative
import CriticalFK.P220RootBoundary
import CriticalFK.P205Level
import CriticalFK.P209Loops

/-! Two fields which agree on `U`, and a disk of an ordinary wall inside `U`: the walls and the
real lifts at the wall agree on `U`. This gives the common internal hierarchy. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209 P202

theorem asTest_top {U : Window} {φ : PlaneTest} (hφ : tsupport φ ⊆ points U) :
    ∃ ψ : Test U, asTest ⊤ ψ = φ := by
  let ψ : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have h : ∃ χ : PlaneTest, ∀ z, χ z = ψ z := ⟨φ, fun _ => rfl⟩
  exact ⟨ψ, by ext z; exact Classical.epsilon_spec h z⟩

/-- Two real lifts of fields which agree on `U` differ there by a multiple of the period. -/
theorem lifts_differ {U : Window} {J J' : AuxiliaryField} (hloc : localField U J = localField U J')
    {h h' : PlaneField} (hh : IsRealLift J h) (hh' : IsRealLift J' h') :
    ∃ i : ℤ, ∀ φ : PlaneTest, tsupport φ ⊆ points U →
      h' φ = h φ + i * commonPeriod * mass φ := by
  obtain ⟨k, rfl⟩ := P205.lift_eq hh
  obtain ⟨k', rfl⟩ := P205.lift_eq hh'
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 hloc
  refine ⟨j + k' - k, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ⟩ := asTest_top hφ
  have h1 := congrArg (fun T : Fld U => T ψ) hj
  simp only [N2_3R.restrictField_apply le_top, N25_2Pin.shift_apply] at h1
  rw [hψ] at h1
  have h2 : mass ψ = mass φ := by
    rw [← hψ]
    unfold mass
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [N2_3R.asTest_eq le_top]
    simp [N2_3R.incl, TestFunction.monoCLM_apply]
  rw [h2] at h1
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, h1]
  push_cast; ring

/-- With one common boundary value on a side in `U` they are equal there. -/
theorem lifts_agree {U : Window} {J J' : AuxiliaryField} (hloc : localField U J = localField U J')
    {h h' : PlaneField} (hh : IsRealLift J h) (hh' : IsRealLift J' h') {f : SphereMap}
    {V : Region} {c : ℝ} (hf : Extended f disc V) (hV : V ⊆ onSphere U) (hc : AngularTrace h f c)
    (hc' : AngularTrace h' f c) {A : Window} (hA : points A ⊆ points U) :
    restrictField A h' = restrictField A h := by
  obtain ⟨i, hi⟩ := lifts_differ hloc hh hh'
  obtain ⟨ψ, h1, h2⟩ := P205.exists_angular
  have h3 : Tendsto (fun n => h' (transportedSleeve ⊤ f 0 n ψ)) atTop
      (𝓝 (c * (∫ t, ψ t) + i * commonPeriod * ∫ t, ψ t)) := by
    refine ((hc 0 ψ h1).add_const _).congr' ?_
    filter_upwards [P205.transported hf 0 h1, P205.mass_sleeve hf 0 h1] with n hn hm
    rw [hi _ (hn.1.trans fun z hz => ?_), hm]
    obtain ⟨w, hw, he⟩ := hV hz
    exact pt_inj he ▸ hw
  have h4 := tendsto_nhds_unique (hc' 0 ψ h1) h3
  have h5 : (i : ℝ) * commonPeriod = 0 := by
    have : (i * commonPeriod) * ∫ t, ψ t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right h2
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply le_top, N2_3R.restrictField_apply le_top, hi _ ?_, h5, zero_mul,
    add_zero]
  have e : (asTest ⊤ φ : ℂ → ℝ) = φ := by
    funext z
    rw [N2_3R.asTest_eq le_top]
    simp [N2_3R.incl, TestFunction.monoCLM_apply]
  rw [e]
  exact φ.tsupport_subset.trans hA

theorem disk_sub_sphere {S : WallSystem} {W : Wall} {s : Side} {U : Window}
    (hW : IsDisk S W s) (hp : pole ∉ W.loop.trace) (h : disk W s ⊆ points U) :
    W.side s ⊆ onSphere U ∧ W.loop.trace ⊆ onSphere U := by
  constructor <;> intro x hx <;> cases x using OnePoint.rec with
  | infty => first | exact (hW.2 hx).elim | exact (hp hx).elim
  | coe z => first | exact ⟨z, h (Or.inl hx), rfl⟩ | exact ⟨z, h (Or.inr hx), rfl⟩

/-- **The same disk, with the same lift, in every copy.** -/
theorem Sample.copies {U : Window} {J : ExtensionArray} (hJ : Sample U J)
    (hN : ∀ t, Nice (J t)) {W : Wall} {s : Side} (hW : IsDisk (walls false (J 0)) W s)
    (hU : disk W s ⊆ points U) : ∃ (n : ℕ → ℕ) (Y : ℕ → Wall), ∀ t,
      walls false (J t) (n t) = some (Y t) ∧ SameWall W (Y t) ∧
      ∀ A : Window, points A ⊆ points U →
        restrictField A (liftAtWall (J t) (Y t)) = restrictField A (liftAtWall (J 0) W) := by
  have hsub := disk_sub_sphere hW ((hN 0).noPole false _ hW.1) hU
  have h1 : ∀ t, ∃ n Y, walls false (J t) n = some Y ∧ SameWall W Y := fun t => by
    obtain ⟨Y, ⟨n, hn⟩, hY⟩ := (loopsFromPortions false U _ _ (hJ.valid 0 false) (hJ.valid t false)
      (hJ.same 0 t false)).1 W hW.1 hsub.2
    exact ⟨n, Y, hn, hY⟩
  choose n Y hn hY using h1
  refine ⟨n, Y, fun t => ⟨hn t, hY t, fun A hA => ?_⟩⟩
  have l0 := (hN 0).lift W hW.1
  have lt := (hN t).lift (Y t) ⟨_, hn t⟩
  have e1 : sideChart (Y t) s = sideChart W s := by
    unfold sideChart; rw [sameWall_side (hY t)]
  have e2 : (Y t).datum s = W.datum s := by unfold Wall.datum; rw [(hY t).2.2]
  have l1 := lt.2 s
  rw [e1, e2] at l1
  exact lifts_agree (hJ.field 0 t) l0.1 lt.1
    (P205.sideChart_spec (valid_of ((hN 0).valid false) hW.1) s).1 hsub.1 (l0.2 s) l1 hA

/-- A wall which separates two points outside `U` avoids every disk inside `U`. -/
theorem root_disjoint {S : WallSystem} (hS : ValidSystem false S) {U : Window} {p q : Sph}
    (hp : p ∉ onSphere U) (hq : q ∉ onSphere U) {R W : Wall} {s : Side} (hR : Occurs S R)
    (hW : Occurs S W) (hU : W.side s ⊆ onSphere U)
    (hsep : (p ∈ R.left ∧ q ∈ R.right) ∨ (q ∈ R.left ∧ p ∈ R.right)) :
    Disjoint R.loop.trace (W.side s) := by
  have hRv := valid_of hS hR
  have hWv := valid_of hS hW
  by_cases he : R.loop = W.loop
  · rw [he]; exact (side_disj hWv s).symm
  have hd := disj_of hS hR hW he
  rcases (opp_sides hWv s).side_of (trace_connected hRv).isPreconnected hd with h | h
  · exfalso
    have hc : IsPreconnected (W.side s)ᶜ := by
      have h1 : (W.side s)ᶜ = W.side (opp s) ∪ W.loop.trace := by
        have h3 := opp_sides hWv s
        ext x
        have h4 : x ∈ W.side s ∪ W.side (opp s) ↔ x ∉ W.loop.trace := by rw [h3.union]; rfl
        have h5 : x ∈ W.side s → x ∉ W.side (opp s) := fun a b => h3.disj.le_bot ⟨a, b⟩
        simp only [mem_union, mem_compl_iff] at h4 ⊢
        tauto
      rw [h1]; exact (side_union_connected hWv _).isPreconnected
    have hpq : ∀ {a b : Sph}, a ∉ onSphere U → b ∉ onSphere U → a ∈ R.left → b ∈ R.right → False :=
      fun {a b} ha hb h1 h2 => by
        have h3 := sub_side (s := .left) hRv hc (disjoint_compl_left.mono_right h)
          ⟨a, fun h => ha (hU h), h1⟩
        exact h2.2 (h3 fun h => hb (hU h))
    exact hsep.elim (fun h => hpq hp hq h.1 h.2) fun h => hpq hq hp h.1 h.2
  · exact ((opp_sides hWv s).disj.mono_right h).symm

/-- The root is an ordinary wall. -/
theorem root_occurs {J : AuxiliaryField} (hJ : ∀ p, ValidSystem p (walls p J)) {root : ℕ}
    {R : Wall} (hR : comparisonWalls J root = some R) (hpar : WallParity false R) :
    Occurs (walls false J) R := by
  rcases Nat.even_or_odd' root with ⟨k, rfl | rfl⟩
  · rw [comparisonWalls_even] at hR
    have h := ((hJ true).1 R ⟨k, hR⟩).2.1
    unfold WallParity at h hpar
    simp only [ite_true, Bool.false_eq_true, ite_false] at h hpar
    omega
  · rw [comparisonWalls_odd] at hR; exact ⟨k, hR⟩

theorem trace_of_slot' {S : WallSystem} {i : ℕ} {W : Wall} (h : S i = some W) :
    wallTrace S i = W.loop.trace := by simp [wallTrace, h]

/-- **The common internal hierarchy**: a disk inside `U` around `z`. -/
theorem commonInternal {U : Window} {J : ExtensionArray} (hJ : Sample U J) (hN : ∀ t, Nice (J t))
    (d : DepthReader) {roots : ℕ → ℕ} {p q : Sph} (hp : p ∉ onSphere U) (hq : q ∉ onSphere U)
    (hr : ∀ t, RingSeparates (J t) (roots t) p q) {W : Wall} {s : Side}
    (hW : IsDisk (walls false (J 0)) W s) (hU : disk W s ⊆ points U) {z : ℂ}
    (hz : pt z ∈ W.side s) : CommonInternalAt d J roots U z := by
  obtain ⟨n, Y, hY⟩ := hJ.copies hN hW hU
  have hWv := valid_of (hJ.valid 0 false) hW.1
  have hcl : closure (points (sideWindow W s)) ⊆ disk W s := by
    rw [points_sideWindow hWv s]
    refine closure_minimal (fun w hw => Or.inl hw) ?_
    exact (disk_compact hWv ((hN 0).noPole false _ hW.1) hW.2).isClosed
  have hsw : ∀ t, sideWindow (Y t) s = sideWindow W s := fun t => by
    unfold sideWindow; rw [sameWall_side (hY t).2.1]
  have hdat : ∀ t, (Y t).datum s = W.datum s := fun t => by
    unfold Wall.datum; rw [(hY t).2.1.2.2]
  have hsel : ∀ t, selectedWall (comparisonWalls (J t)) (2 * n t + 1) = Y t := fun t => by
    unfold selectedWall; rw [comparisonWalls_odd, (hY t).1]; rfl
  let M : HalfNode := rootNode (sideWindow W s) (W.datum s / heightGap)
    (restrictField (sideWindow W s) (liftAtWall (J 0) W))
  have hroot : ∀ t, (callerFrom d (J t) (roots t) (2 * n t + 1) s []).root = M := fun t => by
    show rootNode (sideWindow (selectedWall (comparisonWalls (J t)) (2 * n t + 1)) s)
      ((selectedWall (comparisonWalls (J t)) (2 * n t + 1)).datum s / heightGap)
      (restrictField (sideWindow (selectedWall (comparisonWalls (J t)) (2 * n t + 1)) s)
        (liftAtWall (J t) (selectedWall (comparisonWalls (J t)) (2 * n t + 1)))) = M
    rw [hsel, hdat, hsw, (hY t).2.2 _ (subset_closure.trans (hcl.trans hU))]
  have hnode : ∀ t, (callerFrom d (J t) (roots t) (2 * n t + 1) s []).node = M := fun t => by
    unfold UnroutedCaller.node; rw [hroot]; rfl
  refine ⟨fun t => callerFrom d (J t) (roots t) (2 * n t + 1) s [], fun t => ⟨⟨2 * n t + 1, s, [],
    Y t, (comparisonWalls_odd _ _).trans (hY t).1, ((hJ.valid t false).1 _ ⟨_, (hY t).1⟩).2.1,
    Or.inr ?_, rfl, by rw [hnode]; rfl⟩, ?_, ?_⟩, fun t => ?_⟩
  · obtain ⟨R, hR, hpar, hsep⟩ := hr t
    rw [trace_of_slot' hR]
    refine root_disjoint (hJ.valid t false) hp hq (root_occurs (hJ.valid t) hR hpar) ⟨_, (hY t).1⟩
      ?_ hsep
    rw [sameWall_side (hY t).2.1]
    exact (disk_sub_sphere hW ((hN 0).noPole false _ hW.1) hU).1
  · rw [hnode]
    show z ∈ points (sideWindow W s)
    rw [points_sideWindow hWv s]; exact hz
  · unfold InternalCaller
    rw [hnode]; exact hcl.trans hU
  · have key : ∀ C D : UnroutedCaller, C.node = D.node → SameInternalHierarchy C D := fun C D h => by
      unfold SameInternalHierarchy
      rw [h]; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact key _ _ ((hnode t).trans (hnode 0).symm)

end CriticalFK.P220
