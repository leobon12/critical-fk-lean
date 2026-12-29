import CriticalFK.P615PlanDefs
import CriticalFK.P615MapGood
import CriticalFK.P467Base
import CriticalFK.P438Main
import CriticalFK.P430Geo

/-! P615: **all ways to the disks are good** (`PathsGood`), from `C1`, `C2`, `LinesRemovable`. The laws of the beads are those of `P467`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S41 S44 P467

/-- What a node needs besides `NodeOK`. -/
def LineOK (𝒞 : Set (Set ℂ)) (s : Side) (n : ℕ) (x : Duo) : Prop :=
  (∀ d, IsCut 2 (Cut.raw (x.1, nodeLine s n x.2)) d → Weldable2 (Cut.weld (x.1, nodeLine s n x.2) d)) ∧ (nodeLine s n x.2).finiteTrace ∈ 𝒞

theorem sobolev_nrm {h : HField} (hh : NegSobolev (1 / 8) h) (h0 : h ∈ G0) : NegSobolev (1 / 8) (nrm h) := by
  rw [nrm_eq h0]
  exact S15O3.chg_neg 2 (P430.conf_dil (md_pos h0)) (by norm_num) (by norm_num) hh

theorem bead_line {𝒞 : Set (Set ℂ)} (h𝒞 : ∀ ρL ρR : ℝ, Force ρL → Force ρR → ∀ᵐ c ∂adjLaw 4 ρL ρR, c.finiteTrace ∈ 𝒞) (c2 : S41.C2) (s : Side) {n : ℕ}
    (hn : n ≠ 0) : ∀ᵐ x ∂MB s n, LineOK 𝒞 s n x := by
  have hl := force_left s
  have hr := force_right s
  have gl : (-2 : ℝ) < s.select 0 (-1) := by cases s <;> norm_num [Side.select]
  have gr : (-2 : ℝ) < s.select (-1) 0 := by cases s <;> norm_num [Side.select]
  have hS := (c2 false s.opp).1
  have eq3 : lineLaw false s.opp = adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0) := by cases s <;> rfl
  unfold SecondCut at hS
  rw [eq3] at hS
  have hpr := P289.Q5_geometry_of.2.2.2 _ _ hl hr
  have hS' := cut_nrm hl hr ae_D3 hS
  have hgood := bead_good c2 s hn
  have hsob : ∀ᵐ h ∂D3.map nrm, NegSobolev (1 / 8) h := by
    obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.1 ((P438.ae_sobolev 2 3).and ae_D3))
    have h1 : ∀ᵐ h ∂D3, h ∉ N := measure_eq_zero_iff_ae_notMem.1 zN
    have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    refine ae_map_good measurable_nrm mN.compl h1 fun h hh => ?_
    have := not_not.1 fun hc => hh (hN hc)
    exact sobolev_nrm this.1 this.2
  have hfin : ∃ (t : Side) (F : Bead 2 → ℝ≥0∞), (∀ h, F (Bead.of 2 h) = P438.ess (len 2 t.opp) h) ∧
      ∀ᵐ p ∂(D3.map nrm).prod (adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0)), P438.total F (Cut.side 2 t p) < ⊤ := by
    cases s
    · obtain ⟨F, hm, hF⟩ := P438.exists_lift .left (P438.measurable_len .left)
      exact ⟨.right, F, hF, P438.right_of_cut hS' hm fun T _ => P438.chainBy_finite hF T⟩
    · obtain ⟨F, hm, hF⟩ := P438.exists_lift .right (P438.measurable_len .right)
      exact ⟨.left, F, hF, P438.left_of_cut hS' hm fun T _ => P438.chainBy_finite hF T⟩
  obtain ⟨t, F, hF, hfin⟩ := hfin
  refine ae_pull (p := fun q => (∀ d, IsCut 2 (Cut.raw q) d → Weldable2 (Cut.weld q d)) ∧ q.2.finiteTrace ∈ 𝒞) (measurable_node s n) ?_
  rw [line_law s hn] at hgood ⊢
  filter_upwards [hgood, hfin, Measure.quasiMeasurePreserving_fst.ae hsob, Measure.quasiMeasurePreserving_snd.ae (P438.ae_shape gl gr),
    Measure.quasiMeasurePreserving_snd.ae (h𝒞 _ _ hl hr)] with p hG hT hA hB hC
  have H : P438.CutOK p := ⟨hG, hB.2⟩
  exact ⟨fun d hd => H.weldable hA hB.1 hd (by rw [← P438.total_side H hd t hF]; exact hT), hC⟩

theorem root_line {𝒞 : Set (Set ℂ)} (h𝒞 : ∀ ρL ρR : ℝ, Force ρL → Force ρR → ∀ᵐ c ∂adjLaw 4 ρL ρR, c.finiteTrace ∈ 𝒞) (c1 : S41.C1) (c2 : S41.C2) (s : Side) :
    ∀ᵐ x ∂duoLaw, LineOK 𝒞 s 0 x := by
  have hF : Force (-1) := Or.inr rfl
  have hpr := P289.Q5_geometry_of.2.2.2 _ _ hF hF
  obtain ⟨m, e1, -⟩ := line_cond hF hF
  have e0 : (lineData (-1) (-1)).law = gffLaw hWin (fun _ => 0) := by rw [← const_law]; unfold lineData; norm_num
  have h1 := P438.U4_weldable_of c1 c2 .trunk
  have h2 : ∀ᵐ p ∂D2.prod (adjLaw 4 (-1) (-1)), (∀ d, IsCut 2 (Cut.raw p) d → Weldable2 (Cut.weld p d)) ∧ p.2.finiteTrace ∈ 𝒞 := by
    have h3 : ∀ᵐ p ∂D2.prod (trunkLaw 2), ∀ d, IsCut 2 (Cut.raw p) d → Weldable2 (Cut.weld p d) := h1.mono fun p hp => hp.2
    rw [trunkLaw_two] at h3
    exact h3.and (Measure.quasiMeasurePreserving_snd.ae (h𝒞 _ _ hF hF))
  rw [← e1, e0] at h2
  have h4 := ae_pull (M := D2) (P := gffLaw hWin (fun _ => 0)) (L := S44.line) m h2
  refine h4.mono fun x hx => ?_
  unfold LineOK
  rw [node_zero]; exact hx

theorem lines_ok {𝒞 : Set (Set ℂ)} (h𝒞 : ∀ ρL ρR : ℝ, Force ρL → Force ρR → ∀ᵐ c ∂adjLaw 4 ρL ρR, c.finiteTrace ∈ 𝒞) (c1 : S41.C1) (c2 : S41.C2) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, bead s x σ = some v → NodeOK s σ.length v.duo ∧ LineOK 𝒞 s σ.length v.duo := by
  have h2 : ∀ᵐ x ∂duoLaw, ∀ s σ v, mb s σ x = some v → LineOK 𝒞 s σ.length v.2 := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_
    by_cases h : σ.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 h
      filter_upwards [root_line h𝒞 c1 c2 s] with x hx v hv
      have : v = (0, x) := (Option.some_injective _ hv).symm
      subst this; exact hx
    · have hj : Act σ.length (s, true, σ) := by simp [Act]
      have hp : ∀ᵐ y ∂LB (s, true, σ), LineOK 𝒞 s σ.length y := bead_line h𝒞 c2 s h
      filter_upwards [(levs c1 c2 h).transfer hj hp] with x hx v hv
      refine hx v.2 ?_
      show (mb s σ x).map Prod.snd = _
      rw [hv]; rfl
  filter_upwards [tree_ok c1 c2, h2] with x h1 h2 s σ v hv
  have e : mb s σ x = some (nd v) := by rw [← bead_mb h1 s σ, hv]; rfl
  exact ⟨h1 s σ _ e, h2 s σ _ e⟩

/-- All beads above a bead exist. -/
theorem bead_above {s : Side} {x : Duo} : ∀ {τ σ : List ℕ}, (bead s x (τ ++ σ)).isSome → (bead s x σ).isSome
  | [], _, h => h
  | k :: τ, σ, h => by
    refine bead_above (τ := τ) ?_
    have h' : ((bead s x (τ ++ σ)).bind _).isSome := h
    cases hb : bead s x (τ ++ σ) with
    | none => rw [hb] at h'; exact absurd h' (by simp)
    | some v => rfl

/-- **All ways are good.** -/
theorem paths_good (c1 : S41.C1) (c2 : S41.C2) (rem : S41.LinesRemovable) : ∃ 𝒞 : Set (Set ℂ), S41.RemClass 𝒞 ∧ ∀ R, S49.Reads R → PathsGood R 𝒞 := by
  obtain ⟨𝒞, h𝒞, hadj, -⟩ := rem
  refine ⟨𝒞, h𝒞, fun R hR => ?_⟩
  have hroot : ∀ᵐ x ∂duoLaw, ∀ s, NodeOK s 0 x := ae_all_iff.2 (root_ok c1)
  filter_upwards [lines_ok hadj c1 c2, hroot, hR.split] with x hx hr hsp s σ v hv n hn
  have hσ : σ ≠ [] := by rintro rfl; simp [cell] at hv
  have hb : (bead s x σ).isSome := by
    unfold cell at hv
    rw [ite_eq_right hσ] at hv
    cases h : bead s x σ with
    | none => rw [h] at hv; simp at hv
    | some u => rfl
  set τ := σ.drop (σ.length - n) with hτ
  have hlen : τ.length = n := by rw [hτ, List.length_drop]; omega
  have hb' : (bead s x τ).isSome := bead_above (τ := σ.take (σ.length - n)) (by rw [hτ, List.take_append_drop]; exact hb)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hb'
  obtain ⟨hN, hL⟩ := hx s τ u hu
  obtain ⟨hs1, hs2⟩ := hsp s τ u hu
  rw [hlen] at hN hL hs1 hs2
  have hT : ∀ t, Cut.side 2 t (u.duo.1, nodeLine s n u.duo.2) ∈ T0 (if n = 0 then t.opp else s.opp) := by
    intro t
    split_ifs with h0
    · subst h0
      have hτ0 : τ = [] := List.length_eq_zero_iff.1 hlen
      rw [hτ0] at hu
      have hx' : u.duo = x := by rw [← Option.some_injective _ (show some (⟨0, x, id⟩ : Node) = some u from hu)]
      have h := (hr t).side t
      rw [node_zero] at h ⊢
      rw [hx']; exact h
    · exact hN.side t
  have hrow := fun t => cutList_row (s := t) (x := u.duo) hN.gc (hT t)
  have hcut : IsCut 2 (Cut.raw (u.duo.1, nodeLine s n u.duo.2)) (S49.nodeLists s n u) := fun t => (hrow t).1
  refine ⟨u, hu, hcut, hL.1 _ hcut, hL.2, hs1, hs2, fun hn' k hk => ?_⟩
  have h0 : n ≠ 0 := by rw [hn']; exact fun h => hσ (List.length_eq_zero_iff.1 h)
  have ho := hN.one h0
  have h3 := (hrow s).2.2
  have hTs := hT s
  unfold S49.nodeLists at hk
  rw [ite_eq_right h0] at h3 hTs hk
  refine (ho k).1 ((row_some (x := u.duo) hN.gc hTs k).1 ?_)
  rw [← h3]
  unfold duos
  simpa using hk

end CriticalFK.P615
