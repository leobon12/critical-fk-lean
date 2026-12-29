import CriticalFK.P1896Lists
import CriticalFK.P1896Pair
import CriticalFK.P1759Levels

/-! P1896: what is used of one field J' for one choice of windows, almost surely for the auxiliary law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1896
open S10 S11 P214 P227

/-- The finite set of all means. -/
def Fs : Set ℝ := (fun j : ℤ => (j : ℝ)) '' Icc (-10) 10
theorem Fs_finite : Fs.Finite := (finite_Icc _ _).image _

/-- All means lie in `Fs` (the proof of `P227.means_ae`). -/
theorem mean_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (d : DepthReader) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ r C, CanonicalCaller d J r C → C.node.mean ∈ Fs ∧ C.root.mean ∈ Fs := by
  have hS := ae_all_iff.2 fun k : ℤ => callers_ae h1 hb hh (meas_stp (famMeas_of h1) k) (null_stp h1 k)
  filter_upwards [P223.ae_goodJ h1 hb hh, hS] with J hJ hS r C hC
  obtain ⟨n, σ, a, W, hW, hp, hr, rfl, hC⟩ := hC
  obtain ⟨w₁, -⟩ := P223.comparison_parity hJ.valid hW hp
  have hl := (hJ.valid false).1 W ⟨_, w₁⟩
  have hroot : ∃ k : ℤ, |k| ≤ 5 ∧ (callerFrom d J r n σ a).root.mean = k := by
    have e : (callerFrom d J r n σ a).root.mean = W.datum σ / heightGap := by
      show (selectedWall _ n).datum σ / heightGap = _
      simp [selectedWall, hW]
    have h0 := heightGap_pos.ne'
    have h3 := hl.2.2
    rw [e]
    obtain ⟨e', he, he'⟩ : ∃ e' : ℤ, |e'| ≤ 1 ∧ σ.sign = e' := by
      cases σ
      · exact ⟨-1, by norm_num, by simp [Side.sign]⟩
      · exact ⟨1, by norm_num, by simp [Side.sign]⟩
    have he2 := abs_le.1 he
    refine ⟨W.level + e', abs_le.2 ⟨by omega, by omega⟩, ?_⟩
    simp only [Wall.datum, sideHeight, integerHeight, he']
    push_cast; field_simp
  obtain ⟨k, hk, hke⟩ := hroot
  have hk' := abs_le.1 hk
  refine ⟨?_, k, ⟨by omega, by omega⟩, hke.symm⟩
  obtain ⟨j, hj, hje⟩ := fold_means (h := (callerFrom d J r n σ a).root.field) hke (fun a' ha' j =>
    hS j d r _ ⟨n, σ, a', W, hW, hp, hr, rfl, ha'⟩) a hC
  have hj' := abs_le.1 hj
  refine ⟨k + j, ⟨by omega, by omega⟩, ?_⟩
  show _ = (callerFrom d J r n σ a).node.mean
  rw [show (callerFrom d J r n σ a).node.mean = _ from hje, hke]; push_cast; rfl

/-- All callers are fine in V (the proof of `P227.fine_ae`). -/
theorem fine_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (V : Window) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ (d : DepthReader) r C, CanonicalCaller d J r C → Fine V C.node.domain C.node.mean C.node.field := by
  have hs := famMeas_of h1
  refine callers_ae h1 hb hh (Q := Fine V) ?_ ?_
  · exact NP.Meas.and (Q := fun E m h => (E, halfLayer E m h) ∈ {q : Window × Layer | frontier (points q.1) ⊆ q.2.trace ∧
      q.2.trace ⊆ closure (points q.1) ∧ volume (q.2.trace ∩ points q.1) = 0 ∧ q ∉ P223.bad ∧ Bnd q.1 q.2})
      (meas_layerNP hs (P201.meas_fr.inter (P201.meas_incl.inter (P201.meas_nul.inter (P223.measurable_bad.compl.inter meas_bnd))))) (meas_rdNP hs V)
  · intro E hE m
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
      h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith [heightGap_pos])
    have hq : Measurable fun T : Fld E => (T, halfLayer E m T) := measurable_id.prodMk hF.1
    filter_upwards [ae_of_ae_map hq.aemeasurable hF.2.2.2.1, P223.bad_null h1 E hE m, null_rdNP h1 V E hE m]
      with S ha hb hc
    obtain ⟨B, hB⟩ := exists_nat_ge (|m * heightGap - heightGap| + |m * heightGap + heightGap|)
    refine ⟨⟨ha.1.1, ha.1.2.1, ha.2.1, hb, B, fun n hn => ?_⟩, hc⟩
    have h1 := abs_nonneg (m * heightGap - heightGap)
    have h2 := abs_nonneg (m * heightGap + heightGap)
    rcases ha.2.2.2 n hn with h | h <;> rw [h] <;> linarith

/-- Windows V ⋐ W ⋐ W₂ ⋐ U with a cover of the closure of W by small balls. -/
structure Geo (U V : Window) where
  W : Window
  W₂ : Window
  vw : closure (points V) ⊆ points W
  ww : closure (points W) ⊆ points W₂
  cV : IsCompact (closure (points V))
  cW : IsCompact (closure (points W))
  inside : P598.Inside W₂ U
  δ : ℝ
  near : ∀ x ∈ points V, ∀ y, dist x y < δ → y ∈ points W
  m : ℕ
  A : Balls (closure (points W)) W₂ δ m

theorem exists_geo {U V : Window} (hU : CriticalFK.I01.LeavesRoom U) (hV : P598.Inside V U) : Nonempty (Geo U V) := by
  have step : ∀ {O : Window}, P598.Inside O U → ∃ O' : Window, P598.Inside O' U ∧ closure (points O) ⊆ points O' := fun hO => by
    obtain ⟨K, hK⟩ := P1759.inner_exhausts hU hO
    exact ⟨P1759.inner U K, P1759.inner_inside hU K, hK K le_rfl⟩
  obtain ⟨W, hW, h1⟩ := step hV
  obtain ⟨W₂, hW₂, h2⟩ := step hW
  obtain ⟨δ, hδ, h3⟩ := hV.1.exists_thickening_subset_open W.isOpen h1
  obtain ⟨m, ⟨A⟩⟩ := exists_balls hW.1 h2 hδ
  exact ⟨⟨W, W₂, h1, h2, hV.1, hW.1, hW₂, δ, fun x hx y hy => h3 (mem_thickening_iff.2 ⟨x, subset_closure hx, by rwa [dist_comm]⟩), m, A⟩⟩

variable {U V : Window}

/-- What holds for almost every field. -/
structure Fit (Z : Geo U V) (d : DepthReader) (J : AuxiliaryField) : Prop where
  good : Good J
  fair : P231.Fair J
  lift : ∀ W, Occurs (walls false J) W → LiftAtWall J W (liftAtWall J W)
  fine : ∀ i r C, CanonicalCaller d J r C → Fine (Z.A.B i) C.node.domain C.node.mean C.node.field
  mean : ∀ r C, CanonicalCaller d J r C → C.node.mean ∈ Fs ∧ C.root.mean ∈ Fs

theorem fit_ae (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) (Z : Geo U V) (d : DepthReader) : ∀ᵐ J ∂auxiliaryLaw, Fit Z d J := by
  have a := P201.U6_1a_new
  filter_upwards [good_ae h0 h1 hm, P231.ae_fair a h1.1 h1.2.1, P208.selected_liftAtWall_of h1.1 h1.2.1 false,
    ae_all_iff.2 fun i => fine_ae a h1.1 h1.2.1 (Z.A.B i), mean_ae a h1.1 h1.2.1 d] with J b1 b2 b3 b4 b5
  exact ⟨b1, b2, b3, fun i r C => b4 i d r C, b5⟩

/-- The central wall is wide for all windows in U. -/
def RootK (U : Window) (k : ℕ) (J : AuxiliaryField) (r : ℕ) : Prop :=
  ∃ R, comparisonWalls J r = some R ∧ WallParity false R ∧ ∀ U' : Window, U' ≤ U → Wide U' k R.loop

theorem RootK.ok {k r : ℕ} {J : AuxiliaryField} (h : RootK U k J r) {U' : Window} (hU : U' ≤ U) : RootOK U' k J r := by
  obtain ⟨R, h1, h2, h3⟩ := h
  have e : P223.cwall J r = R := by simp [P223.cwall, selectedWall, h1]
  exact ⟨by rw [h1]; simp, by rw [e]; exact h2, by rw [e]; exact h3 U' hU⟩

theorem Geo.le2 (Z : Geo U V) : Z.W₂ ≤ U := fun _ hx => Z.inside.2 (subset_closure hx)
theorem Geo.leW (Z : Geo U V) : Z.W ≤ Z.W₂ := fun _ hx => Z.ww (subset_closure hx)

/-- **The finite lists**, the same for fields which agree in W₂. -/
structure Data (Z : Geo U V) (d : DepthReader) where
  O₀ : ℕ → AuxiliaryField → Window
  O : ℕ → AuxiliaryField → Fin Z.m → Window
  P : ℕ → AuxiliaryField → Set CellPattern
  R : ℕ → AuxiliaryField → Set (Pic Z.m)
  finP : ∀ k J, (P k J).Finite
  finR : ∀ k J, (R k J).Finite
  leV : ∀ k J, V ≤ O₀ k J
  leB : ∀ k J i, Z.A.B i ≤ O k J i
  same : ∀ k J J', localField Z.W₂ J = localField Z.W₂ J' → O₀ k J = O₀ k J' ∧ O k J = O k J' ∧ P k J = P k J' ∧ R k J = R k J'
  G : Set AuxiliaryField
  ae : ∀ᵐ J ∂auxiliaryLaw, J ∈ G
  walls : ∀ J ∈ G, ∀ J' ∈ G, localField Z.W₂ J = localField Z.W₂ J' → ∀ p, P209.SameIn (onSphere Z.W₂) (walls p J) (walls p J')
  pat : ∀ J ∈ G, ∀ k r C, RootK U k J r → CanonicalCaller d J r C →
    (CrossingCaller C (points (O₀ k J)) (points Z.W) → restrictCaller C (O₀ k J) [] ∈ P k J) ∧ Z.A.pic (O k J) C ∈ R k J

theorem exists_data (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) (hf : S10.U6_1f_measurability) (Z : Geo U V) {d : DepthReader} (hd : IsGraphDepth d) :
    Nonempty (Data Z d) := by
  obtain ⟨G, g1, g2⟩ := P231.ae_same_walls h1.2.1 h1.2.2.1 Z.W₂
  choose v l hl using fun k => lists h0 h1 hm hf hd Z.cV Z.vw k
  choose v' l' hl' using fun (k : ℕ) (i : Fin Z.m) => lists h0 h1 hm hf hd (Z.A.comp i) (Z.A.sub i) k
  have eW : ∀ {J J'}, localField Z.W₂ J = localField Z.W₂ J' → localField Z.W J = localField Z.W J' := fun e => P223.localField_le Z.leW e
  have eB : ∀ {J J'}, localField Z.W₂ J = localField Z.W₂ J' → ∀ i, localField (Z.A.B' i) J = localField (Z.A.B' i) J' := fun e i => P223.localField_le (Z.A.le i) e
  have hB : ∀ k J i, Z.A.B i ≤ P223.rwin (v' k i (localField (Z.A.B' i) J)).1 := fun k J i x hx => (v' k i (localField (Z.A.B' i) J)).2.1 (subset_closure hx)
  let R : ℕ → AuxiliaryField → Set (Pic Z.m) := fun k J => (univ.pi fun i => insert none (insert (some none)
    ((fun p => some (some (P223.shrink (Z.A.B i) p))) '' {p | p ∈ l' k i (localField (Z.A.B' i) J)}))) ×ˢ (Fs ×ˢ (univ ×ˢ (univ ×ˢ Fs)))
  refine ⟨⟨fun k J => P223.rwin (v k (localField Z.W J)).1, fun k J i => P223.rwin (v' k i (localField (Z.A.B' i) J)).1, fun k J => {p | p ∈ l k (localField Z.W J)}, R,
    fun k J => (l k _).finite_toSet, fun k J => ?_, fun k J x hx => (v k (localField Z.W J)).2.1 (subset_closure hx), hB, fun k J J' e => ?_,
    G ∩ {J | (∀ r C, CanonicalCaller d J r C → C.node.mean ∈ Fs ∧ C.root.mean ∈ Fs) ∧ (∀ k r C, RootOK Z.W k J r → CanonicalCaller d J r C →
      CrossingCaller C (points (P223.rwin (v k (localField Z.W J)).1)) (points Z.W) → restrictCaller C (P223.rwin (v k (localField Z.W J)).1) [] ∈ l k (localField Z.W J)) ∧
      ∀ k i r C, RootOK (Z.A.B' i) k J r → CanonicalCaller d J r C →
      CrossingCaller C (points (P223.rwin (v' k i (localField (Z.A.B' i) J)).1)) (points (Z.A.B' i)) →
        restrictCaller C (P223.rwin (v' k i (localField (Z.A.B' i) J)).1) [] ∈ l' k i (localField (Z.A.B' i) J)}, ?_, ?_, ?_⟩⟩
  · exact (Finite.pi fun i => (((l' k i _).finite_toSet.image _).insert _).insert _).prod (Fs_finite.prod (finite_univ.prod (finite_univ.prod Fs_finite)))
  · have e2 := eB e
    refine ⟨by simp only [eW e], by simp only [e2], by simp only [eW e], by simp only [R, e2]⟩
  · filter_upwards [g1, mean_ae P201.U6_1a_new h1.1 h1.2.1 d, ae_all_iff.2 hl, ae_all_iff.2 fun k => ae_all_iff.2 (hl' k)] with J a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  · exact fun J hJ J' hJ' e p => g2 J hJ.1 J' hJ'.1 e p
  · rintro J ⟨-, a2, a3, a4⟩ k r C hr hC
    refine ⟨a3 k r C (hr.ok (Z.leW.trans Z.le2)) hC, fun i _ => ?_, (a2 r C hC).1, mem_univ _, mem_univ _, (a2 r C hC).2⟩
    show look C _ _ _ ∈ _
    unfold look
    split_ifs with q1 q2
    · refine Or.inr (Or.inr ⟨_, a4 k i r C (hr.ok ((Z.A.le i).trans Z.le2)) hC q1, ?_⟩)
      simp only [P223.shrink_restrict C (show points (Z.A.B i) ⊆ _ from hB k J i) []]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

end CriticalFK.P1896
#print axioms CriticalFK.P1896.fit_ae
#print axioms CriticalFK.P1896.exists_data
