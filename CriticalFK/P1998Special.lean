import CriticalFK.P1998Rel
import CriticalFK.P1622Plan

/-! P1998: for z = 0, a = 1 and no balls the general pieces are the pieces of `P1622Plan`: whoever proves the general ones has proved `P1622.Gap1` to `Gap4` and `Gap6` to `Gap8`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1621 P1622 P598

theorem seen_one (V : Window) : seen 0 1 V = V := by
  apply TopologicalSpace.Opens.ext
  ext w; simp [seen]

theorem reframe_one (v : SurfaceInput) : reframe 0 1 v = v := by
  unfold reframe
  simp only [affine_id, id, Homeomorph.symm_apply_apply]

theorem fields_one {t : ℝ} {U : Window} {ρ : ℝ} {p : Fields × Fields} : MovedFields t 0 1 U ∅ ρ p ↔ FieldsLinked t U p := by
  have h0 : shift p.1.1 0 = p.1.1 := by
    ext φ
    change p.1.1 φ + regular ⊤ (fun _ => 0) φ = p.1.1 φ
    rw [Lib.N25_2.regular_apply (locallyIntegrable_const 0 |>.locallyIntegrableOn _)]; simp
  unfold MovedFields FieldsLinked
  rw [zoom_id]
  change (p.2.2 = p.1.2 ∧ _) ↔ _
  rw [h0]
  refine and_congr eq_comm (exists_congr fun f => and_congr_right fun _ => ⟨fun h => ?_,fun h W _ => by rw [h]⟩)
  have := h ⊤ (by simp)
  rwa [restrict_top, restrict_top] at this

theorem ends_one {V O : Window} {n : ℕ} {D D' : K13.Data} : MovedEnds 0 1 V O n D D' ↔ SharedEnds V O n D D' := by
  have hp : ∀ k k', Partner 0 1 D D' k k' ↔ k' = k := fun k k' => by unfold Partner; rw [ite_eq_left ⟨rfl,rfl⟩]
  have hf : (zoomFields 0 1 0 (D.1.1.2.1,D.1.1.1)).2 = D.1.1.1 := by rw [zoom_id]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    rw [ite_eq_left ⟨rfl,rfl⟩] at h2
    simp only [hp, affine_id, id, seen_one, Option.map_id] at h1 h3 h4 h5 h6
    exact ⟨h1.trans hf,h2,h3,fun k hk hm => h4 k hk k hm rfl,fun k hm hi => h5 k k hm rfl hi,fun k hm hi => h6 k k hm rfl hi⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    refine ⟨h1.trans hf.symm,by rw [ite_eq_left ⟨rfl,rfl⟩]; exact h2,by rw [affine_id]; exact h3,?_,?_,?_⟩ <;>
      simp only [hp, affine_id, id, seen_one, Option.map_id]
    · rintro k hk k' hm rfl; exact h4 _ hk hm
    · rintro k k' hm rfl hi; exact h5 _ hm hi
    · rintro k k' hm rfl hi; exact h6 _ hm hi

theorem link_one {t : ℝ} {U W : Window} {ρ : ℝ} {m : ℕ} {v v' : FieldInput} : MovedLink t 0 1 U W ∅ ρ m v v' ↔ Linked t U W m v v' :=
  ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨fields_one.1 h1,reframe_one v.1 ▸ h2,reframe_one v.1 ▸ h3,reframe_one v.1 ▸ h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨fields_one.2 h1,(reframe_one v.1).symm ▸ h2,(reframe_one v.1).symm ▸ h3,(reframe_one v.1).symm ▸ h4⟩⟩

theorem image_one (K : Set ℂ) : (fun w : ℂ => 0 + 1 * w) '' K = K := by simp

theorem charts_one {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {K : Set ℂ} {W : Window} {e e' : LocalChartType}
    {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} : MovedCharts x y 0 1 K W e e' q ↔ TwinCharts x y K W e e' q := by
  unfold MovedCharts TwinCharts
  rw [image_one, seen_one, affine_id]
  rfl

theorem from_one {R : ℝ → Window → SurfaceInput → SurfaceInput → Prop} (h : FromMoved R) : FromShared R := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V W hO hV hW
  obtain ⟨B,G,b1,b2,b3,b4⟩ := h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' 0 1 ∅ one_ne_zero U O V W hO hV hW
  refine ⟨B,G,b1,b2,b3,fun n r hr r' hr' hf hs => ?_⟩
  have := b4 1 one_pos (by simp) n r hr r' hr' (fields_one.2 hf) (ends_one.2 hs)
  rwa [reframe_one] at this

theorem gap1_of (h : SharedMoves) : P1622.Gap1 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V hO hV P _ p1 p2 hP n
  have sh : Shrinking x y t 0 1 U ∅ (fun j : ℕ => 1 / ((j : ℝ) + 1)) fun _ => P :=
    ⟨fun j => by positivity,tendsto_one_div_add_atTop_nhds_zero_nat,by simp,fun _ => p1,fun _ => p2,fun _ => hP.mono fun p hp => fields_one.2 hp⟩
  obtain ⟨B,Γ,-,b2,b3⟩ := h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' 0 1 ∅ one_ne_zero U O V hO hV _ (fun _ => P) sh n
  have fin := fun j => (b3 j).1.finite
  let M := (Measure.sum Γ).toFinite
  have m1 : M ≪ Measure.sum Γ := toFinite_absolutelyContinuous _
  have m2 : Measure.sum Γ ≪ M := absolutelyContinuous_toFinite _
  refine ⟨M,⟨inferInstance,?_,?_⟩,?_,?_,?_⟩
  · refine (m1.map measurable_fst).trans ?_
    rw [Measure.map_sum measurable_fst.aemeasurable]; exact Measure.absolutelyContinuous_sum_left fun j => (b3 j).1.left
  · refine (m1.map measurable_snd).trans ?_
    rw [Measure.map_sum measurable_snd.aemeasurable]; exact Measure.absolutelyContinuous_sum_left fun j => (b3 j).1.right
  · have hF : Measurable fieldsAt := readFields_measurable.comp measurable_fst
    refine (m1.map (hF.prodMap hF)).trans ?_
    rw [Measure.map_sum (hF.prodMap hF).aemeasurable]; exact Measure.absolutelyContinuous_sum_left fun j => (b3 j).2.1
  · exact m1.ae_le (Measure.ae_sum_iff.2 fun j => (b3 j).2.2.1.mono fun r hr => ends_one.1 hr)
  · intro N' hN h'
    have h1 := Measure.ae_sum_iff.1 (m2.ae_le (h' ()))
    filter_upwards [ae_all_iff.2 fun j => (b3 j).2.2.2 N' hN (h1 j),b2] with r hr ⟨j,hj⟩ using hr j hj

theorem gap6_of (h : MovedTwins) : P1622.Gap6 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr U W hW K hK hKW e G hG hg
  obtain ⟨E,e1,e2,e3⟩ := h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr 0 1 ∅ one_ne_zero U W hW K hK hKW e G hG
    (by rw [image_one, seen_one]; exact hg)
  refine ⟨E,e1,e2,fun m Γ hΓ hl => ?_⟩
  obtain ⟨Λ,l1,l2,l3,l4⟩ := e3 1 one_pos (by simp) m Γ hΓ (hl.mono fun r hr => link_one.2 hr)
  exact ⟨Λ,l1,l2,l3,l4.mono fun q ⟨e',hq⟩ => ⟨e',charts_one.1 hq⟩⟩

theorem gap7_of (h : MovedPlaces) : P1622.Gap7 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr U W hW K hK hKW m Λ hΛ hl
  filter_upwards [h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr 0 1 ∅ 1 one_ne_zero one_pos U W (by simp) hW K hK hKW m Λ hΛ (hl.mono fun r hr => link_one.2 hr)]
    with q hq e e' hc r
  have := hq e e' (charts_one.2 hc) r
  rwa [affine_id] at this

theorem gap8_of (h : MovedNames) : P1622.Gap8 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr U W hW K hK hKW m Λ hΛ hl
  filter_upwards [h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr 0 1 ∅ 1 one_ne_zero one_pos U W (by simp) hW K hK hKW m Λ hΛ (hl.mono fun r hr => link_one.2 hr)]
    with q hq e e' hc
  exact hq e e' (charts_one.2 hc)

end CriticalFK.P1998
