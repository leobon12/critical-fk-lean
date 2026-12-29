import CriticalFK.P2071Move
import CriticalFK.P1995Plan

/-! P2071: `P1995.Gap6`. The block of y covers K and stays in W, for all seeds near the exact ones at typical points of y. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2071
open I01 P701 P1621 P1622 P598 P1998 P1995

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}

theorem slice_same {r r' : MosaicRequest} (h : SameRequest r r') (hs : Slice r') : Slice r := by
  cases r <;> cases r' <;> trivial

/-- One exact cut. -/
theorem block_at {z a : ℂ} (ha : a ≠ 0) {K : Set ℂ} (hK : IsCompact K) {W : Window} {e : LocalChartType} {p : Ω × MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds}
    (hp : Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) (hE : Exact x y z a e p ω' h' l' w₀) :
    ∃ V ∈ 𝓝 w₀, ∀ w ∈ V, Typical y (mixed e ω' l' w₀ w) → ∀ c', Settled x y e.1 h' c' p (mixed e ω' l' w₀ w) → ∀ b' : Fin c'.blocks, b'.val = e.2.val →
      BlockProtects .marks y c' b' K (mixed e ω' l' w₀ w) ∧ PlacesInside (points W) (blockPlaces .marks y c' b' (mixed e ω' l' w₀ w)) := by
  obtain ⟨c, b⟩ := e
  obtain ⟨ω, u⟩ := p
  obtain ⟨⟨-, ⟨bound, hst⟩, -, hnear⟩, -, hin⟩ := hp
  dsimp only at hE hst hnear hin ⊢
  have hRx : P1824.Real x c (ω, u) := Eventually.mono hst fun j hj => hj.2
  obtain ⟨B, hB⟩ := P1625.affine_homeo z ha
  have hpt : ∀ w : ℂ, B (pt w) = pt (z + a * w) := fun w => by rw [hB]; rfl
  have hBK : B '' (pt '' K) = pt '' ((fun w => z + a * w) '' K) := by
    simp only [image_image, hpt]
  have hlen := hE.form.length
  let G := gaugeMap .marks (y.sphere ω').1
  let C : Set ST1.Sphere := G.symm '' (pt '' K)
  have hC : IsCompact C := (hK.image OnePoint.continuous_coe).image G.symm.continuous
  -- a set of the sphere and the set before the chart is applied
  have back : ∀ (m : MosaicMarks) (i : ℕ), Disjoint C (rawAt y h' ω' m i) ↔ Disjoint (pt '' K) (pieceAt y h' (ω', m) i) := fun m i => by
    rw [pieceAt_raw, ← disjoint_image_iff G.injective, ← image_comp]
    have : (G ∘ G.symm) '' (pt '' K) = pt '' K := by
      rw [G.self_comp_symm, image_id]
    rw [this]
  have hpiece : ∀ i, pieceAt y h' (ω', (w₀, l')) i = B ⁻¹' pieceAt x c.key.requests (ω, u) i := fun i => by rw [hB]; exact hE.pieces i
  have hdis : ∀ i, i ∉ c.groups.getD b.val [] → Disjoint C (rawAt y h' ω' (w₀, l') i) := fun i hi => by
    rw [back, hpiece]
    have h1 := apart_of_near (hK.image (by fun_prop)) hnear hi
    rw [← hBK] at h1
    exact disjoint_left.2 fun v hv hv' => disjoint_left.1 h1 (mem_image_of_mem B hv) hv'
  have hcov : ∀ v, ∃ i < (mosaicRequests h').length, v ∈ rawAt y h' ω' (w₀, l') i := fun v => by
    obtain ⟨i, hi, h1⟩ := cover_at hRx (B (G v))
    have h2 : G v ∈ pieceAt y h' (ω', (w₀, l')) i := by rw [hpiece]; exact h1
    rw [pieceAt_raw] at h2
    exact ⟨i, by rw [hlen]; exact hi, by obtain ⟨v', hv', he⟩ := h2; rwa [← G.injective he]⟩
  have hsame : ∀ w, ∀ i ∈ {i | i ∈ c.groups.getD b.val []}, rawAt y h' ω' (mix (blockMarks ⟨c, b⟩) w₀ w, l') i = rawAt y h' ω' (w₀, l') i := fun w i hi => by
    have h1 := block_piece y (e := ⟨c, b⟩) hE.form ω' l' w₀ w hi
    unfold mixed at h1
    rw [pieceAt_raw, pieceAt_raw] at h1
    exact G.injective.image_injective h1
  have hne : ∀ i r', (mosaicRequests h')[i]? = some r' → Slice r' → (rawAt y h' ω' (w₀, l') i).Nonempty := fun i r' hr' hs => by
    have hi : i < (mosaicRequests c.key.requests).length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hr').1
    have hr := List.getElem?_eq_getElem hi
    have hs' := slice_same (hE.form.form i _ _ hr hr').1 hs
    obtain ⟨v, hv⟩ : (rawAt x c.key.requests ω u i).Nonempty := raw_nonempty <| Eventually.mono hRx fun j hj => by
      rw [cell_eq hr]
      exact (slice_nonempty hs' (hj.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at hr)))).image _
    have h1 : B.symm (gaugeMap .marks (x.sphere ω).1 v) ∈ pieceAt y h' (ω', (w₀, l')) i := by
      rw [hpiece, mem_preimage, B.apply_symm_apply, pieceAt_raw]
      exact mem_image_of_mem _ hv
    rw [pieceAt_raw] at h1
    exact image_nonempty.1 ⟨_, h1⟩
  have key : ∀ i ∈ Iio (mosaicRequests h').length, ∀ᶠ w in 𝓝 w₀, i ∉ c.groups.getD b.val [] → ∀ c' : FiniteChartCode, c'.key.requests = h' →
      Typical y (ω', (mix (blockMarks ⟨c, b⟩) w₀ w, l')) → P1824.Real y c' (ω', (mix (blockMarks ⟨c, b⟩) w₀ w, l')) →
      Disjoint C (rawAt y h' ω' (mix (blockMarks ⟨c, b⟩) w₀ w, l') i) := fun i hi => by
    by_cases hI : i ∈ c.groups.getD b.val []
    · exact .of_forall fun w h => absurd hI h
    · exact (piece_moves (I := {i | i ∈ c.groups.getD b.val []}) hC hcov hsame (fun i _ hi => hdis i hi) hne hE.bands hi hI).mono fun w hw _ => hw
  refine ⟨_, (eventually_all_finite (finite_Iio _)).2 key, fun w hw T c' hS b' hb => ?_⟩
  obtain ⟨bound', hst'⟩ := hS.stable
  have hRy : P1824.Real y c' (mixed ⟨c, b⟩ ω' l' w₀ w) := Eventually.mono hst' fun j hj => hj.2
  have hg : c'.groups.getD b'.val [] = c.groups.getD b.val [] := by rw [hS.groups, hb]
  have hq := hS.requests
  unfold mixed at T hRy ⊢
  constructor
  · refine protects_of_apart T hRy b' hK fun i hi hI => ?_
    rw [hg] at hI
    rw [hq] at hi ⊢
    exact (back _ i).1 (hw i hi hI c' hq T hRy)
  · refine inside_of_pieces T hRy b' W.isOpen fun i hi => ?_
    rw [hg] at hi
    rw [hq]
    have h1 := block_piece y (e := ⟨c, b⟩) hE.form ω' l' w₀ w hi
    unfold mixed at h1
    rw [h1, hpiece]
    intro v hv
    obtain ⟨v', hv', he⟩ := pieces_inside hRx hin hi hv
    refine ⟨a⁻¹ * (v' - z), hv', B.injective ?_⟩
    rw [hpt, ← he]
    congr 1
    field_simp
    ring

/-- **`P1995.Gap6`**: the block of y covers K and stays in W. -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1995.Gap6 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl
  refine ⟨toMeasurable (y.primary.law.prod mosaicMarkLaw) {p | ¬ Typical y p}, measurableSet_toMeasurable _ _, ?_,
    .of_forall fun r => .of_forall fun u hu _ h' l' w₀ hE => ?_⟩
  · rw [measure_toMeasurable]
    exact ae_iff.1 (typical_ae h1 h3 hC h9 hy.1)
  · obtain ⟨V, hV, H⟩ := block_at ha hK (hg _ hu) hE
    refine ⟨V, hV, fun w hw hn => H w hw ?_⟩
    by_contra h
    exact hn (subset_toMeasurable _ _ h)

end CriticalFK.P2071
#print axioms CriticalFK.P2071.Gap6_of
