import CriticalFK.P493Plan

/-! Gap 7 of the P493 plan: bad nearness is unlikely uniformly over all joint laws with the
prescribed marginals. First the deterministic part on one good sample, then the extraction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P717
open S48 P493

variable {Ω : Type} [MeasurableSpace Ω]

theorem jump_isSome {v : S07.CornerPath} {j : ℕ} (h : 0 < S07.jumpSize v j) :
    (S07.jumpEnumeration v j).isSome := by
  unfold S07.jumpSize at h
  cases he : S07.jumpEnumeration v j with
  | none => rw [he] at h; exact (lt_irrefl _ h).elim
  | some _ => rfl

/-- One good sample: the fillings `C` along the subsequence `R`, consistent along `t`. -/
theorem nearOff_at (hD : PlanDeterministicNear) {O : OpenStep Ω} {T : TreeSpace Ω}
    {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ} {N : ℕ → O.Out → ℕ} {o : O.Out} {ω : Ω}
    (hres : ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = O.per n o) →
      ∃ L : LevelData, (∀ n, L.x n = O.fill n o (C n)) ∧
        Level T (O.tree o ω) L ∧ LateSmall T (O.tree o ω) L ∧
        ∀ j, (T.piece (O.tree o ω) j).isSome →
          if pick (T.path (O.tree o ω)) = some j then
            T.shift j (O.tree o ω) = ω ∧ ∀ᶠ n in atTop, L.child j n = C n
          else ∀ ε > 0, ∀ᶠ n in atTop,
            FullNear T 0 ε (L.child j n) (T.shift j (O.tree o ω)))
    (hk : ∀ n (C : FDisk), C.1.1 = O.per n o → (O.fill n o C).1.1 = k n)
    (hN : ∀ n (C : FDisk), C.1.1 = O.per n o →
      S03.diskVolume (O.fill n o C).1.2 = N n o + S03.diskVolume C.1.2)
    (harea : Tendsto (fun n => (N n o : ℝ) * areaUnit (k n)) atTop
      (𝓝 (planExteriorArea T (O.tree o ω) ((pick (T.path (O.tree o ω))).getD 0))))
    (hj : ∃ j, pick (T.path (O.tree o ω)) = some j ∧ (T.piece (O.tree o ω) j).isSome)
    {R t : ℕ → ℕ} (hR : StrictMono R) (ht : StrictMono t)
    (C : ℕ → FDisk) (hC : ∀ n, (C n).1.1 = O.per (R n) o)
    (hcons : ∀ L : LevelData, L.x = (fun n => O.fill (R n) o (C n)) →
      Level T (O.tree o ω) L → Consistent T (O.tree o ω) (L.sub t))
    (hpinch : Tendsto (fun n => relativePinch (C n).1) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, NearOff ε
      (planHole T (O.tree o ω) ((pick (T.path (O.tree o ω))).getD 0))
      (O.fill (R (t n)) o (C (t n))).1 (T.disk (O.tree o ω)) := by
  obtain ⟨j, hpick, hpiece⟩ := hj
  rw [hpick, Option.getD_some] at harea ⊢
  obtain ⟨C', hp, he⟩ := extend_fillings (fun n => O.per n o) R hR.injective C hC
  obtain ⟨L, hLx, hL, hLate, hKids⟩ := hres C' hp
  have hRt : StrictMono (R ∘ t) := hR.comp ht
  have hchild := hKids j hpiece
  rw [ite_eq_left hpick] at hchild
  have hx : (L.sub R).x = fun n => O.fill (R n) o (C n) := by
    funext n
    change L.x (R n) = _
    rw [hLx, he]
  have hev : ∀ᶠ n in atTop, (L.sub (R ∘ t)).child j n = C (t n) := by
    filter_upwards [hRt.tendsto_atTop.eventually hchild.2] with n hn
    exact hn.trans (he (t n))
  have hnear := hD Ω T (O.tree o ω) (L.sub (R ∘ t)) j (level_sub hL hRt.tendsto_atTop)
    (hcons (L.sub R) hx (level_sub hL hR.tendsto_atTop))
    (lateSmall_sub hLate hRt.tendsto_atTop) hpiece ?_ ?_ ?_ ε hε
  · filter_upwards [hnear] with n hn
    have hxn : (L.sub (R ∘ t)).x n = O.fill (R (t n)) o (C (t n)) := congrFun hx (t n)
    rwa [hxn] at hn
  · intro i hi hij δ hδ
    have hc := hKids i hi
    rw [ite_eq_right (fun h => hij (Option.some.inj (h.symm.trans hpick)))] at hc
    exact hRt.tendsto_atTop.eventually (hc δ hδ)
  · apply (hpinch.comp ht.tendsto_atTop).congr'
    filter_upwards [hev] with n hn
    rw [hn]; rfl
  · apply (harea.comp hRt.tendsto_atTop).congr'
    filter_upwards [hev] with n hn
    have hxn : (L.sub (R ∘ t)).x n = O.fill (R (t n)) o (C (t n)) := congrFun hx (t n)
    have hs : (L.sub (R ∘ t)).size n = k (R (t n)) := by
      change ((L.sub (R ∘ t)).x n).1.1 = _
      rw [hxn]; exact hk _ _ (hC _)
    rw [hn, hs, hxn, hN _ _ (hC _)]
    push_cast
    simp only [Function.comp_apply]
    ring

#print axioms nearOff_at
end CriticalFK.P717
