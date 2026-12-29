import CriticalFK.P2185Generic
import CriticalFK.P2231

/-! P2255, part 1, probability: **the length of a rim is no integer combination of the lengths of the rims above it** (`rims_new`). The length of a child is the size of a jump of its mother (`P2066.Facts.jump_of`); no jump of a path of the split has a given size
(`P1311.split_misses`), and `P2185.lift` brings this to every caller, for sizes which are functions of what is above the caller. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2255
open S08 S07 I01 P598 P1645 P2185
open P1153 (path tot G)
open P2036 (nd)

/-- One path of the split, in any unit: no jump has the size c. -/
theorem split_size {L c : ℝ} (hL : 0 < L) : ∀ᵐ v ∂uniformSplitLaw 1, ∀ τ, G (P661.limPath v L) τ ≠ 0 → |G (P661.limPath v L) τ| ≠ c := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf := split_finite
  have mG : Measurable fun q : CornerPath × ℝ≥0 => G (P661.limPath q.1 L) q.2 := P1311.G_measurable.comp (((P1677.measurable_lim L).comp measurable_fst).prodMk measurable_snd)
  have hn : NullMeasurableSet {v | ¬ ∃ τ : ℝ≥0, G (P661.limPath v L) τ ≠ 0 ∧ |G (P661.limPath v L) τ| = c} (uniformSplitLaw 1) :=
    (MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) _ (E := {q : CornerPath × ℝ≥0 | G (P661.limPath q.1 L) q.2 ≠ 0 ∧ |G (P661.limPath q.1 L) q.2| = c})
      ((measurableSet_eq_fun mG measurable_const).compl.inter (measurableSet_eq_fun mG.abs measurable_const))).compl
  have main : ∀ᵐ v ∂uniformSplitLaw 1, ¬ ∃ τ : ℝ≥0, G (P661.limPath v L) τ ≠ 0 ∧ |G (P661.limPath v L) τ| = c := by
    refine P1644.ae_mix hk.aemeasurable hn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
    have h := P149.L5_1_of
    filter_upwards [(h.2 _ hz).2.1, P1311.corner_misses h.1 (h.2 _ hz).1 (c / L)] with v h2 h3
    rintro ⟨τ, h4, h5⟩
    rcases P1311.jump_scaled h2 hL τ with h | ⟨n, h⟩
    · exact h4 h
    · exact h3 n (div_pos (h5 ▸ abs_pos.2 h4) hL) (by rw [eq_div_iff hL.ne', mul_comm, ← h, h5])
  exact main.mono fun v hv τ h1 h2 => hv ⟨τ, h1, h2⟩

/-- An integer combination of the length at the address and the lengths above it. -/
def mix {a : List ℕ} (e : Fin a.length → ℤ) (d : ℤ) (U : Up a) : ℝ := ∑ i, (e i : ℝ) * tot (U.1 i) 0 + d * U.2.2

theorem mix_meas {a : List ℕ} (e : Fin a.length → ℤ) (d : ℤ) : Measurable (mix e d) := by
  unfold mix
  refine (Finset.measurable_sum _ fun i _ => measurable_const.mul ((P1311.tot_measurable 0).comp ((measurable_pi_apply i).comp measurable_fst))).add (measurable_const.mul measurable_snd.snd)

/-- The length of the rim at an address. -/
def rimAt (L : PrimaryLimit) (A : S12.Address) : ℝ := P594.perimOf (L.tree A)

/-- The lengths at the prefixes of a. -/
def upto (L : PrimaryLimit) (s : Bool) (a : List ℕ) : Submodule ℤ ℝ := Submodule.span ℤ (range fun i : Fin (a.length + 1) => rimAt L (S48.sideAddress s (a.take i)))

variable {Ω : Type} [MeasurableSpace Ω]

theorem size_ae {p : PrimaryData Ω} [IsProbabilityMeasure p.law] (hC : ChainLaw) (hp : P965.Extraction p) (hm : HasMosaicLimits p) (s : Bool) (a : List ℕ) (e : Fin a.length → ℤ) (d : ℤ) :
    ∀ᵐ ω ∂p.law, 0 < (above (p.limit ω) s a).2.2 → ∀ τ, G (pathAt (p.limit ω) (S48.sideAddress s a)) τ ≠ 0 → |G (pathAt (p.limit ω) (S48.sideAddress s a)) τ| ≠ mix e d (above (p.limit ω) s a) := by
  have mG : Measurable fun q : ((Up a × ℝ) × S12.SidePath) × ℝ≥0 => G q.1.2 q.2 := P1311.G_measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have k := lift hC hp hm s a (B := {y | ∃ τ : ℝ≥0, 0 < y.1.1.2.2 ∧ G y.2 τ ≠ 0 ∧ |G y.2 τ| = mix e d y.1.1}) (fun μ _ => by
      refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ (E := {q : ((Up a × ℝ) × S12.SidePath) × ℝ≥0 | 0 < q.1.1.1.2.2 ∧ G q.1.2 q.2 ≠ 0 ∧ |G q.1.2 q.2| = mix e d q.1.1.1}) ?_
      exact (measurableSet_lt measurable_const measurable_fst.fst.fst.snd.snd).inter ((measurableSet_eq_fun mG measurable_const).compl.inter
        (measurableSet_eq_fun mG.abs ((mix_meas e d).comp measurable_fst.fst.fst))))
    (.of_forall fun r => ?_)
  · filter_upwards [k] with ω h h1 τ h2 h3
    exact h ⟨τ, h1, h2, h3⟩
  · by_cases hl : 0 < r.1.2.2
    · filter_upwards [split_size (c := mix e d r.1) hl] with v hv
      rintro ⟨τ, -, h2, h3⟩
      exact hv τ h2 h3
    · exact .of_forall fun v ⟨_, h, _⟩ => hl h

/-- **The length of a child is new**: no integer combination of the lengths of the callers above it. -/
theorem rims_new (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {y : RawSurfaceData Ω} (hy : IsSurface κ y) :
    ∀ᵐ ω ∂y.primary.law, ∀ (s : Bool) (a : List ℕ) (n : ℕ), rimAt (y.primary.limit ω) (S48.sideAddress s (a ++ [n])) ∉ upto (y.primary.limit ω) s a := by
  obtain ⟨hp, hm⟩ := P590.extraction_of hy
  have hprob : IsProbabilityMeasure y.primary.law := by
    rcases hp with h | ⟨n, h⟩
    exacts [(P964.ext_raw hT hF ⟨h, hm⟩).prob, (P964.ext_exact hT hF h).prob]
  have hC : ChainLaw := P1679.Gap6_of hT hF P1678.Gap5_of
  have key := ae_all_iff.2 fun s : Bool => ae_all_iff.2 fun a : List ℕ => ae_all_iff.2 fun e : Fin a.length → ℤ => ae_all_iff.2 fun d : ℤ => size_ae hC hp hm s a e d
  filter_upwards [key, P1860.fit_ae hT hF hy] with ω h S s a n hn
  have F := P2066.facts_of S.1
  have tot0 : ∀ A, rimAt (y.primary.limit ω) A = tot (pathAt (y.primary.limit ω) A) 0 := fun A => (F.perim A).symm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hn
  have hG : ∀ A i, ∃ τ, G (pathAt (y.primary.limit ω) A) τ ≠ 0 ∧ rimAt (y.primary.limit ω) (kid A i) = |G (pathAt (y.primary.limit ω) A) τ| := fun A i => by
    have H := S.1.sam.fine
    obtain ⟨I, τ, h1, hI, hk⟩ := P1483.kid_step H.base H.full (F.tree.node A) i
    exact ⟨τ, h1, by rw [P2066.kid_child]; exact (P1848.kid_perim H (F.tree.node A) hI hk).symm⟩
  obtain ⟨τ, h1, h2⟩ := hG (S48.sideAddress s a) n
  have hpos : 0 < (above (y.primary.limit ω) s a).2.2 := by
    change 0 < (y.primary.limit ω).perimeter _
    rw [P594.perimeter_eq]
    obtain ⟨v, hv, hg⟩ := P964.present S.1.sam.typ.conv.good (S48.sideAddress s a)
    rw [hv]; exact hg.start
  refine h s a (fun i => c i.castSucc) (c (Fin.last _)) hpos τ h1 ?_
  rw [← h2, ← P2231.side_child, ← hc, Fin.sum_univ_castSucc]
  unfold mix
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, tot0]; rfl
  · rw [zsmul_eq_mul]
    change _ * rimAt _ (S48.sideAddress s (a.take a.length)) = _ * (y.primary.limit ω).perimeter _
    rw [List.take_length, P594.perimeter_eq]; rfl

end CriticalFK.P2255
