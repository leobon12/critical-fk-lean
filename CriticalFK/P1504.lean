import CriticalFK.P1504Record
import CriticalFK.P1502

/-! Seventh piece of the plan for L10.15: a word with a large bridge after the windows shows
its record, and all strict buffers hold. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1504
open CriticalFK.I01 CriticalFK.P578 CriticalFK.P1502

section Sample
variable {e : PassageCase} {d : ℕ} {r P : ℝ} {R : PassageRecord} {T' : SegmentTrace}
  {s' : ℕ} {B : S20.RawBlock S20.DiskPayload} {G : List Move}
  {y : TargetedSample} {s j : ℕ} {J : S08.Filling} {z₀ : ℤ}

theorem buffers (he : e.Valid d) (hk : e.kind = .negative) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hR : RegularRecord e r P R) (hb : y.base = centre e r)
    (hW : centre e r + outerCut e r true + tailLength r ≤ y.trace.steps.length)
    (F : Facts e r P R y.trace y.base s j J z₀) (hJ : J.1 = j) (hB : R.helper = some B)
    (hG : InnerFits e r P R (lossSlot e r R z₀ j) (seamNear e P) (seamNear e P) s' G)
    (hT' : G ++ blockWord B <+: T'.steps) (hp' : T'.perimeter = j) {tail : List S08.RawMove} :
    S20.Buffered e.regime r P (buffersOf e r P 0 ⟨y.trace, y.base, ⟨.negative, s⟩,
      some (lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail)⟩)
      e.hasHelper (decide (e.kind ≠ .none)) true := by
  have hP0 : 0 < P := by linarith
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
  have hf : e.half.forward = true := he.2.2.2.2.2 hk
  obtain ⟨p1,p2,p3,p4,p5⟩ := places he hr
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  obtain ⟨n1,n2,n3,n4⟩ := near_bounds he hP
  obtain ⟨i1,i2,i3,-,-⟩ := inner_path he hk hr hP hR hB hG hT'
  have off := offset_small (T' := T') (tail := tail) he hP F hJ hG.1
  obtain ⟨c1,c2⟩ := F.slot_bounds he hP
  have ho := F.order
  have hts : y.base ≤ s := by omega
  obtain ⟨o1,o2,o3⟩ := F.outside he hP hts
  have hl := F.loss
  have hc := helper_cuts he hr
  have hrb : (recordBound e P : ℝ) < e.bound * P + 1 := Nat.ceil_lt_add_one s7.le
  set Q := lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail with hQ
  have fits : PassageView.Fits ⟨y.trace, y.base, ⟨.negative, s⟩, some Q⟩ e := by
    refine ⟨by simp [hk], by simp⟩
  have hy1 : (lossSlot e r R z₀ j).toNat < J.1 := by
    have : (lossSlot e r R z₀ j : ℝ) < (j : ℤ) := by push_cast; linarith
    have h1 : lossSlot e r R z₀ j < j := by exact_mod_cast this
    have : (0 : ℝ) < lossSlot e r R z₀ j := by linarith
    have h2 : 0 < lossSlot e r R z₀ j := by exact_mod_cast this
    omega
  have hmar : ∀ ccw, Q.before.margin (y.trace.fillingAt s) Q.slot ccw = j := fun ccw => by
    rw [F.filling]; exact (margin_initial J hy1 ccw).trans hJ
  have hQt : Q.run.trace = T' := rfl
  have hlab : PassageView.label ⟨y.trace, y.base, ⟨.negative, s⟩, some Q⟩ e =
    y.trace.label y.base e.half.coordinate := rfl
  unfold buffersOf
  rw [ite_eq_right (not_not.2 fits)]
  simp only [hh, hlab, hk, hf, S20.Buffered, ite_true, reduceCtorEq, ite_false, Option.map_some,
    Option.getD_some, hmar, hQt, or_self]
  refine ⟨by linarith, hP0, ?_, fun _ => ⟨?_, ?_⟩, ?_, fun _ => ⟨by linarith, by linarith, ?_⟩,
    ?_, ?_, ?_⟩
  · have hK : 0 < ((e.regime.v : ℝ) / 5 - e.regime.inset) * P := by linarith
    refine sup_lt hK fun j' hj => sup_lt hK fun a _ => ?_
    rw [Finset.mem_Icc] at hj
    obtain ⟨u,hu⟩ : ∃ u : ℕ, (y.base : ℤ) + j' = u := ⟨((y.base : ℤ) + j').toNat, by omega⟩
    rw [hu, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    have := F.central u (by omega) (by omega) a
    linarith
  · have hK : 0 < ((e.regime.v : ℝ) / 5 - e.regime.inset) * P := by linarith
    refine sup_lt hK fun k hj => sup_lt hK fun a _ => ?_
    rw [Finset.mem_range] at hj
    rw [run_path _ _ (show k ≤ Q.run.trace.steps.length by rw [hQt]; omega), hQt,
      Nat.cast_natAbs, Int.cast_abs]
    have := i2 k (by omega) a
    linarith
  · linarith
  · intro i
    split_ifs with h1 h2 h3
    · have : (jump e : ℝ) * P < leastOn (y.base - outerCut e r false)
          (y.base + outerCut e r true) (fun u => y.trace.height u - y.trace.floor u) 0 := by
        refine least_gt (Or.inl (by omega)) fun u _ hu => ?_
        have h1 := abs_le.1 (F.small u (by omega) 0)
        have h2 := abs_le.1 (F.small u (by omega) 1)
        have := F.perimeter
        unfold SegmentTrace.height SegmentTrace.floor
        push_cast; linarith [h1.1, h2.1]
      push_cast; linarith
    · refine least_gt (Or.inl F.order) fun u h1 h2 => ?_
      have := (F.clear he hP hts h1 h2).1
      push_cast; linarith
    · refine least_gt (Or.inl F.order) fun u h1 h2 => ?_
      have := (F.clear he hP hts h1 h2).2
      push_cast; linarith
    · obtain ⟨a1,a2⟩ := F.clear he hP hts F.order le_rfl
      have b1 := neg_le_abs ((y.trace.label y.base e.half.coordinate : ℝ) - y.trace.height s)
      have b2 := le_abs_self ((y.trace.label y.base e.half.coordinate : ℝ) - y.trace.floor s)
      push_cast
      simp only [lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [ite_eq_right (by omega)]
    refine toNat_gt ?_
    have : (jump e : ℝ) * P / 2 < leastOn 0 (helperOuterCut e r)
        (fun u => T'.height u - T'.floor u) 0 := by
      refine least_gt (Or.inl (Nat.zero_le _)) fun u _ hu => ?_
      have h1 := abs_le.1 (i3 u hu 0)
      have h2 := abs_le.1 (i3 u hu 1)
      unfold SegmentTrace.height SegmentTrace.floor
      rw [hp']
      push_cast; linarith [h1.1, h2.1]
    push_cast; linarith
  · have h1 : (0:ℝ) < e.regime.eta := by exact_mod_cast he.1.1
    push_cast; positivity
  · rw [hb]; push_cast; linarith
  · have h2 : (centre e r : ℝ) + outerCut e r true + tailLength r ≤ y.trace.steps.length := by
      exact_mod_cast hW
    rw [hb]; push_cast; linarith

end Sample

theorem Gap7_of : CriticalFK.P578.Gap7 := by
  intro e d he hk
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  obtain ⟨r₀,hr0,hunit⟩ := unit_large (max 1 (1 / (e.regime.v : ℝ)))
  refine ⟨r₀, fun r hr => ?_⟩
  intro P R hR hpl A Gm Gp Z₀ Z₁ j J Z hw sA s0 s1 hj1 hj2 hJ
  have hP : 1 ≤ P := (le_max_left _ _).trans (hunit r hr)
  have hvP : 1 ≤ (e.regime.v : ℝ) * P := by
    have : 1 / (e.regime.v : ℝ) ≤ P := (le_max_right _ _).trans (hunit r hr)
    rwa [div_le_iff₀' hv] at this
  have hr1 : 1 ≤ r := hr0.trans hr
  obtain ⟨hA,hZ,hg⟩ := hw
  have hsp : mainWord R A Gm Gp Z = mainWord R A Gm Gp Z₀ ++
    (F14.Step.bridge (sideOf e.half.coordinate) j, J) :: Z₁ := main_split R A Gm Gp Z₀ Z₁ _
  rw [hsp]
  refine ⟨wide he hr1 hP hR hA hg sA s0 s1 hj2, fun y hy => ?_⟩
  obtain ⟨y1,-,y3,y4⟩ := hy
  have hp : 100 * ((jump e : ℝ) * P) ≤ y.trace.perimeter := by
    have : (y.trace.perimeter : ℝ) = y.main.1 := rfl
    rw [this]; linarith
  have F : Facts e r P R y.trace y.base (centre e r + outerCut e r true + Z₀.length) j J
      (wsum Z₀ e.half.coordinate) := by
    rw [y3]; exact facts he hk hr1 hP hR hA hg sA s0 hj1 hp y4
  refine ⟨(aperture_view he hk hP F).2, ?_⟩
  rintro ⟨E,B,G,hE,hB,hG,hT'⟩
  have hsJ : y.source < J.1 := by
    have h1 := (abs_le.1 hG.1).2
    have h2 := (F.slot_bounds he hP).2
    have h3 := (near_bounds he hP).2.2.2
    obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
    have h4 : (y.source : ℝ) < j := by push_cast at h1; linarith
    rw [hJ]; exact_mod_cast h4
  have hview := view_eq he hk hP F hJ hsJ hE
  have hZl : Z₀.length + (Z₁.length + 1) = tailLength r := by
    rw [← hZ]; simp [Z]
  have hW : centre e r + outerCut e r true + tailLength r ≤ y.trace.steps.length := by
    have h1 := y4.length_le
    rw [List.length_append, List.length_cons, (lengths he hr1 hR hA hg).2.2] at h1
    omega
  constructor
  · change S20.Buffered _ _ _ _ _ _ _
    rw [hview]
    exact buffers he hk hr1 hP hR y3 hW F hJ hB hG hT' hJ
  · rw [hview]
    exact record_read he hk hr1 hP hvP hR hpl hA hg ((List.prefix_append _ _).trans y4) y3 F hJ
      hB hG hT'

end CriticalFK.P1504
