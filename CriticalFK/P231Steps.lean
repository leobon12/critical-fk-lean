import CriticalFK.P231Cells

/-! P231, part (1), deterministic: means and flags along a sweep; the sweep which never stops; one wall
inside the common window, with its lift, in two copies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P231
open S10 S11 P214 P223 P202

section
variable {J : AuxiliaryField} (hJ : Fair J) {W : Wall} (hW : Occurs (walls false J) W) (s : Side)

theorem swp_snoc (J : AuxiliaryField) (W : Wall) (s : Side) (a : List ℕ) (i : ℕ) :
    swp J W s (a ++ [i]) = nextHalf (baseMean W s) (swp J W s a) i := from_snoc _ _ _ _ a i

/-- A child in the flags of its parent. -/
theorem child_flags {c : ℝ} {N : HalfNode} {i : ℕ} (h : (nextHalf c N i).present = true) :
    Live N ∧ CellIndex N.domain (lay N) i ∧
      ((nextHalf c N i).active = true ↔ (nextHalf c N i).mean ≠ c - 2 ∧ (nextHalf c N i).mean ≠ c + 2) := by
  have h1 := of_decide_eq_true h
  refine ⟨⟨h1.1, h1.2.1⟩, h1.2.2, ⟨fun h2 => (of_decide_eq_true h2).2, fun h2 => decide_eq_true ⟨h1, h2⟩⟩⟩

include hJ hW

/-- The means move by one. -/
theorem child_mean {a : List ℕ} {i : ℕ} (hp : (swp J W s (a ++ [i])).present = true) :
    (swp J W s (a ++ [i])).mean = (swp J W s a).mean - 1 ∨ (swp J W s (a ++ [i])).mean = (swp J W s a).mean + 1 := by
  rw [swp_snoc] at hp ⊢
  obtain ⟨hl, hi, -⟩ := child_flags hp
  have h := ((fine_facts hJ hW s).2.1 a hl).2.2 i hi
  have hg := heightGap_pos.ne'
  show (lay (swp J W s a)).label i / heightGap = _ ∨ (lay (swp J W s a)).label i / heightGap = _
  rcases h with h | h
  · left; rw [h]; field_simp
  · right; rw [h]; field_simp

/-- Live nodes: the base mean at even depth, a neighbour at odd depth. -/
theorem live_mean (a : List ℕ) (hl : Live (swp J W s a)) :
    (Even a.length → (swp J W s a).mean = baseMean W s) ∧
      (¬ Even a.length → (swp J W s a).mean = baseMean W s - 1 ∨ (swp J W s a).mean = baseMean W s + 1) := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun h => absurd (by simp) h⟩
  | append_singleton a i ih =>
    have hp := hl.1
    have hm := child_mean hJ hW s hp
    have hf := hp
    rw [swp_snoc] at hf
    obtain ⟨hla, -, hact⟩ := child_flags hf
    obtain ⟨n1, n2⟩ := hact.1 (by have := hl.2; rwa [swp_snoc] at this)
    rw [← swp_snoc] at n1 n2
    obtain ⟨e1, e2⟩ := ih hla
    have hlen : (a ++ [i]).length = a.length + 1 := by simp
    rw [hlen, Nat.even_add_one]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases e2 h with h1 | h1 <;> rcases hm with h2 | h2 <;> rw [h1] at h2
      · exact absurd (h2.trans (by ring)) n1
      · rw [h2]; ring
      · rw [h2]; ring
      · exact absurd (h2.trans (by ring)) n2
    · rwa [e1 (not_not.1 h)] at hm

/-- A present node at odd depth is live. -/
theorem odd_live {a : List ℕ} (ho : ¬ Even a.length) (hp : (swp J W s a).present = true) : Live (swp J W s a) := by
  obtain ⟨b, i, rfl⟩ : ∃ b i, a = b ++ [i] := by
    rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
    · subst h0; exact absurd (by simp) ho
    · exact ⟨b, i, by simpa using h0⟩
  have hm := child_mean hJ hW s hp
  have hf := hp
  rw [swp_snoc] at hf
  obtain ⟨hlb, -, hact⟩ := child_flags hf
  have hb : Even b.length := by
    have hlen : (b ++ [i]).length = b.length + 1 := by simp
    rw [hlen, Nat.even_add_one, not_not] at ho; exact ho
  rw [(live_mean hJ hW s b hlb).1 hb] at hm
  refine ⟨hp, ?_⟩
  rw [swp_snoc]
  refine hact.2 ?_
  rw [← swp_snoc]
  rcases hm with h | h <;> rw [h] <;> constructor <;> intro h' <;> linarith

theorem present_int : ∀ a, (swp J W s a).present = true → ∃ k : ℤ, (swp J W s a).mean = k := by
  intro a
  induction a using List.reverseRecOn with
  | nil => exact fun _ => P211.mean_int W s
  | append_singleton a i ih =>
    intro hp
    have hf := hp
    rw [swp_snoc] at hf
    obtain ⟨k, hk⟩ := ih (child_flags hf).1.1
    rcases child_mean hJ hW s hp with h | h
    · exact ⟨k - 1, by rw [h, hk]; push_cast; ring⟩
    · exact ⟨k + 1, by rw [h, hk]; push_cast; ring⟩

/-- **The sweep which never stops** has every present node, live, with the same data. -/
theorem free_node : ∀ a, (swp J W s a).present = true →
    let N := from' (baseMean W s + 1 / 2) (sideWindow W s) (baseMean W s) (baseField J W s) a
    Live N ∧ N.domain = (swp J W s a).domain ∧ lay N = lay (swp J W s a) := by
  suffices h : ∀ a, (swp J W s a).present = true →
      from' (baseMean W s + 1 / 2) (sideWindow W s) (baseMean W s) (baseField J W s) a =
        ⟨(swp J W s a).domain, (swp J W s a).mean, (swp J W s a).field, true, true⟩ by
    intro a ha
    rw [h a ha]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  intro a
  induction a using List.reverseRecOn with
  | nil => exact fun _ => rfl
  | append_singleton a i ih =>
    intro hp
    have hf := hp
    rw [swp_snoc] at hf
    obtain ⟨hl, hi, -⟩ := child_flags hf
    obtain ⟨k, hk⟩ := present_int hJ hW s _ hp
    obtain ⟨z, hz⟩ := P211.mean_int W s
    rw [from_snoc, ih hl.1]
    have hm : (swp J W s (a ++ [i])).mean = (lay (swp J W s a)).label i / heightGap := by rw [swp_snoc]; rfl
    have h0 : (true = true ∧ true = true ∧ CellIndex (swp J W s a).domain (lay (swp J W s a)) i) := ⟨rfl, rfl, hi⟩
    have hne : ∀ e : ℤ, (lay (swp J W s a)).label i / heightGap ≠ baseMean W s + 1 / 2 + e := fun e he => by
      rw [← hm, hk, hz] at he
      have h1 : ((2 * (k - z - e) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : 2 * (k - z - e) = 1 := by exact_mod_cast h1
      omega
    have h1 : (lay (swp J W s a)).label i / heightGap ≠ baseMean W s + 1 / 2 - 2 ∧
        (lay (swp J W s a)).label i / heightGap ≠ baseMean W s + 1 / 2 + 2 :=
      ⟨fun h => hne (-2) (by rw [h]; push_cast; ring), fun h => hne 2 (by rw [h]; push_cast; ring)⟩
    rw [swp_snoc]
    exact congrArg₂ (HalfNode.mk _ _ _) (decide_eq_true h0) (decide_eq_true ⟨h0, h1⟩)

/-- No child of a present node, terminal or not, contains a neighbourhood of a rim point. -/
theorem free_no_bad {a : List ℕ} (hp : (swp J W s a).present = true) :
    ((swp J W s a).domain, lay (swp J W s a)) ∉ bad := by
  obtain ⟨h1, h2, h3⟩ := free_node hJ hW s a hp
  have h := (fine_facts hJ hW s).2.2 a.length
  intro hb
  exact h ⟨a, rfl, h1, by rw [h2, h3]; exact hb⟩
end

/-- `P220.lifts_agree` when the side lies in the window up to the pole. -/
theorem lifts_agree' {U : Window} {J J' : AuxiliaryField} (hloc : localField U J = localField U J')
    {h h' : PlaneField} (hh : IsRealLift J h) (hh' : IsRealLift J' h') {f : SphereMap}
    {V : Region} {c : ℝ} (hf : Extended f disc V) (hV : ∀ z, pt z ∈ V → z ∈ points U) (hc : AngularTrace h f c)
    (hc' : AngularTrace h' f c) {A : Window} (hA : points A ⊆ points U) :
    restrictField A h' = restrictField A h := by
  obtain ⟨i, hi⟩ := P220.lifts_differ hloc hh hh'
  obtain ⟨ψ, h1, h2⟩ := P205.exists_angular
  have h3 : Tendsto (fun n => h' (transportedSleeve ⊤ f 0 n ψ)) atTop
      (𝓝 (c * (∫ t, ψ t) + i * commonPeriod * ∫ t, ψ t)) := by
    refine ((hc 0 ψ h1).add_const _).congr' ?_
    filter_upwards [P205.transported hf 0 h1, P205.mass_sleeve hf 0 h1] with n hn hm
    rw [hi _ (hn.1.trans fun z hz => hV z hz), hm]
  have h4 := tendsto_nhds_unique (hc' 0 ψ h1) h3
  have h5 : (i : ℝ) * commonPeriod = 0 := by
    have : (i * commonPeriod) * ∫ t, ψ t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right h2
  refine IGBlueprint.Lib.N25_2Pin.fld_ext fun φ => ?_
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply le_top, IGBlueprint.Lib.N2_3R.restrictField_apply le_top, hi _ ?_, h5,
    zero_mul, add_zero]
  have e : (asTest ⊤ φ : ℂ → ℝ) = φ := by
    funext z
    rw [IGBlueprint.Lib.N2_3R.asTest_eq le_top]
    simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply]
  rw [e]
  exact φ.tsupport_subset.trans hA

/-- **One wall in two copies**: a side which lies in the common window, up to the pole. -/
theorem base_copy {U : Window} {J J' : AuxiliaryField} (hJ : Fair J) (hJ' : Fair J')
    (hloc : P209.SameIn (onSphere U) (walls false J) (walls false J')) (hfld : localField U J = localField U J')
    (hL : ∀ W, Occurs (walls false J) W → LiftAtWall J W (liftAtWall J W))
    (hL' : ∀ W, Occurs (walls false J') W → LiftAtWall J' W (liftAtWall J' W)) {W : Wall}
    (hW : Occurs (walls false J) W) {s : Side} (hU : closure (points (sideWindow W s)) ⊆ points U) :
    ∃ n Y, walls false J' n = some Y ∧ Y.side s = W.side s ∧ ∀ a, swp J' Y s a = swp J W s a := by
  have hWv := valid_of (hJ.good.valid false) hW
  obtain ⟨Y, ⟨n, hn⟩, hY⟩ := hloc.1 W hW
    (trace_closure hWv (hJ.good.ok W hW).1 s hU)
  have hYo : Occurs (walls false J') Y := ⟨n, hn⟩
  have hside := P220.sameWall_side hY s
  refine ⟨n, Y, hn, hside, fun a => ?_⟩
  have e1 : sideChart Y s = sideChart W s := by unfold sideChart; rw [hside]
  have e2 : Y.datum s = W.datum s := by unfold Wall.datum; rw [hY.2.2]
  have l0 := hL W hW
  have lt := hL' Y hYo
  have l1 := lt.2 s
  rw [e1, e2] at l1
  have hsub : points (sideWindow W s) ⊆ points U := subset_closure.trans hU
  have hf := lifts_agree' hfld l0.1 lt.1 (P205.sideChart_spec hWv s).1
    (fun z hz => hsub (by rw [P209.points_sideWindow hWv]; exact hz)) (l0.2 s) l1 hsub
  have hw : sideWindow Y s = sideWindow W s := by unfold sideWindow; rw [hside]
  have key : ∀ (V : Window) (m : ℝ), V = sideWindow W s → m = baseMean W s →
      from' m V m (restrictField V (liftAtWall J' Y)) a = swp J W s a := by
    rintro _ _ rfl rfl
    rw [hf]; rfl
  exact key (sideWindow Y s) (baseMean Y s) hw (by unfold baseMean; rw [e2])

end CriticalFK.P231
