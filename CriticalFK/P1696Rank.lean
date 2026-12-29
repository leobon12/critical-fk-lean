import CriticalFK.P1696Tree

/-! P1696: the perimeters of the children of a node are the sizes of the jumps of its path, in decreasing order; so the path determines them. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1696
open S08 I01 P1153 P1159 P1163 P560

theorem child_ne (a : S12.Address) (k : ℕ) : P873.child a k ≠ [] ∧ P873.child a k ≠ [0] := by
  unfold P873.child
  split_ifs with h
  · simp
  · refine ⟨by simp, fun h1 => h ?_⟩
    have := congrArg List.length h1
    simp only [List.length_append, List.length_singleton] at this
    exact List.length_eq_zero_iff.1 (by omega)

theorem child_inj {a : S12.Address} {k k' : ℕ} (h : P873.child a k = P873.child a k') : k = k' := by
  unfold P873.child at h
  split_ifs at h <;> simpa using h

/-- Equal perimeters, one of them at a child: the same address. -/
theorem same_address {t : S12.PrimaryInput} (ht : Fine t) {a l : S12.Address} {k : ℕ}
    (h : P594.perimOf (t (P873.child a k)) = P594.perimOf (t l)) : P873.child a k = l := by
  by_contra hne
  rcases ht.extra.apart _ _ hne h with h1 | h1
  · exact (child_ne a k).1 h1.1
  · exact (child_ne a k).2 h1.1

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}

theorem perim_lim (g : P1374.Base (seqData P x t H) ()) (ht : Fine t) (b : S12.Address) :
    Tendsto (fun j => (P594.diskPerimeter b (x j) : ℝ) / P j) atTop (𝓝 (P594.perimOf (t b))) := by
  obtain ⟨w, hw, -⟩ := ht.good.node b
  have h0 : (limitOf t).perimeter b = P594.perimOf (t b) := P594.perimeter_eq _ _
  rw [← h0]
  exact P874.length_limit (p := seqData P x t H) (ω := ()) g.scale hw (g.node _) (.of_forall fun j d hd => by
    have hd : finiteCaller (x j) b = some d := hd
    change (P594.diskPerimeter b (x j) : ℝ) / P j = _
    simp only [P594.diskPerimeter, hd]; rfl)

/-- The child cut off at a jump has the perimeter of the jump. -/
theorem cuts_size (g : P1374.Base (seqData P x t H) ()) (ht : Fine t) {a : S12.Address} {v} (hv : t a = .inr v) {k : ℕ} {I : ℕ → ℕ}
    {τ : ℝ≥0} (hI : P1374.At (seqData P x t H) () a v I τ) (hk : Cuts x a k I) :
    P594.perimOf (t (P873.child a k)) = |G (path v) τ| := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨j, h1, h2, ⟨e, ca, q1, q2, q3⟩, hr, hP⟩ := ((Metric.tendsto_nhds.1 (perim_lim g ht (P873.child a k)) (ε / 3) (by positivity)).and
    ((hI.size g hv (show 0 < ε / 3 by positivity)).and (hk.and ((g.ring a (ε / 3) (by positivity)).and
      ((show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0))))).exists
  have h2 : abs ((stepSize e.step : ℝ) / P j - |G (path v) τ|) ≤ ε / 3 := h2 e q1
  have h5 : (P594.diskPerimeter (P873.child a k) (x j) : ℝ) = e.child.filling.1 := by
    simp [P594.diskPerimeter, q3, P505.detachedCaller_disk]
  rw [h5, Real.dist_eq, abs_lt] at h1
  have htr : requestTrace (x j) a = callerTrace (x j).2.1 ca := by simp [requestTrace, q2]
  have he := List.mem_of_getElem? q1
  have h6 := child_size (htr ▸ he) (by positivity : 0 ≤ ε / 3 * P j) (hr e he)
  have h8 := div_le_div_of_nonneg_right h6.1 hP.le
  have h9 := div_le_div_of_nonneg_right h6.2 hP.le
  rw [sub_div, mul_div_cancel_right₀ _ hP.ne'] at h9
  rw [abs_le] at h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem perims_anti (g : P1374.Base (seqData P x t H) ()) (hF : P1483.Full (seqData P x t H) ()) (ht : Fine t) (a : S12.Address) :
    StrictAnti fun k => P594.perimOf (t (P873.child a k)) := by
  refine strictAnti_nat_of_succ_lt fun k => lt_of_le_of_ne ?_ fun h => ?_
  · refine le_of_tendsto_of_tendsto (perim_lim g ht _) (perim_lim g ht _) ?_
    filter_upwards [hF (P873.child a k), hF (P873.child a (k + 1)), (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0]
      with j ⟨d, h1, _⟩ ⟨d', h2, _⟩ hP
    have h1 : finiteCaller (x j) (P873.child a k) = some d := h1
    have h2 : finiteCaller (x j) (P873.child a (k + 1)) = some d' := h2
    simp only [P594.diskPerimeter, h1, h2]
    rw [P873.finiteCaller_child] at h1 h2
    obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨c', hc', h2⟩ := Option.bind_eq_some_iff.1 h2
    cases hc.symm.trans hc'
    exact div_le_div_of_nonneg_right (by exact_mod_cast children_sorted _ c (Nat.le_succ k) h2 h1) hP.le
  · have := child_inj (same_address ht h)
    omega

/-- The perimeters of the children are the sizes of the jumps. -/
theorem perims_range (g : P1374.Base (seqData P x t H) ()) (hF : P1483.Full (seqData P x t H) ()) (ht : Fine t) {a : S12.Address} {v}
    (hv : t a = .inr v) : range (fun k => P594.perimOf (t (P873.child a k))) = {y | ∃ τ, G (path v) τ ≠ 0 ∧ y = |G (path v) τ|} := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨I, τ, h0, hI, hk⟩ := P1483.kid_step g hF hv k
    exact ⟨τ, h0, cuts_size g ht hv hI hk⟩
  · rintro ⟨τ, h0, rfl⟩
    have hpart : (niceVal t a).2 = P1160.part v := by unfold niceVal; rw [hv]; rfl
    have hlast := (ht.nice a).good.last τ (by rw [hpart]; exact h0)
    rw [hpart] at hlast
    have hlast : (τ : ℝ) < (life v).toReal := hlast
    obtain ⟨I, k, hI, hk⟩ := P1374.jump_kid g hv (τ := τ) (by
      rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]; linarith) h0
    exact ⟨k, cuts_size g ht hv hI hk⟩

end

/-- **Equal paths, equal perimeters of the children.** -/
theorem perims_eq {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {t t' : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {H' : ∀ j, Placement (x' j)}
    (g : P1374.Base (seqData P x t H) ()) (hF : P1483.Full (seqData P x t H) ()) (ht : Fine t)
    (g' : P1374.Base (seqData P' x' t' H') ()) (hF' : P1483.Full (seqData P' x' t' H') ()) (ht' : Fine t') {a a' : S12.Address} {v v'}
    (hv : t a = .inr v) (hv' : t' a' = .inr v') (h : path v = path v') (k : ℕ) :
    P594.perimOf (t (P873.child a k)) = P594.perimOf (t' (P873.child a' k)) := by
  have h1 := (perims_anti g hF ht a).neg
  have h2 := (perims_anti g' hF' ht' a').neg
  have h3 := (perims_range g hF ht hv).trans ((by rw [h] : _ = _).trans (perims_range g' hF' ht' hv').symm)
  have h4 := (StrictMono.range_inj_of_wellFoundedLT h1 h2).1 (by
    have := congrArg (fun s : Set ℝ => Neg.neg '' s) h3
    simpa only [← range_comp, Function.comp_def] using this)
  exact neg_injective (congrFun h4 k)

end CriticalFK.P1696
