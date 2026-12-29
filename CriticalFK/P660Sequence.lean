import CriticalFK.P660Caller

/-! P660: along a sequence of near pairs: the glued sphere and one placement for each term. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal
namespace CriticalFK.P660
open S48 S09 ST3 S03
open ST1 hiding Sphere

/-- A family of properties which are weaker for larger `η`: one choice serves all `η`. -/
theorem diagonal {H : ℕ → Type} (h0 : ∀ j, Nonempty (H j)) {R : ∀ j, ℝ → H j → Prop} (hm : ∀ j η η' h, η ≤ η' → R j η h → R j η' h)
    (h : ∀ η > 0, ∀ᶠ j in atTop, ∃ x, R j η x) : ∃ x : ∀ j, H j, ∀ η > 0, ∀ᶠ j in atTop, R j η (x j) := by
  let S : ℕ → Set ℝ := fun j => {η | 0 < η ∧ ∃ x, R j η x}
  have hb : ∀ j, BddBelow (S j) := fun j => ⟨0, fun η h => h.1.le⟩
  have hx : ∀ j, ∃ x : H j, (S j).Nonempty → ∃ η < sInf (S j) + 1 / ((j : ℝ) + 1), R j η x := by
    intro j
    by_cases hS : (S j).Nonempty
    · obtain ⟨η, hη, hlt⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right (sInf (S j)) (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity))
      obtain ⟨x, hx⟩ := hη.2
      exact ⟨x, fun _ => ⟨η, hlt, hx⟩⟩
    · exact ⟨(h0 j).some, fun h => absurd h hS⟩
  choose x hx using hx
  refine ⟨x, fun η hη => ?_⟩
  filter_upwards [h (η / 2) (half_pos hη), tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hη))] with j h1 h2
  have h3 : η / 2 ∈ S j := ⟨half_pos hη, h1⟩
  obtain ⟨η', h4, h5⟩ := hx j ⟨_, h3⟩
  exact hm j η' η _ (by linarith [csInf_le (hb j) h3]) h5

theorem mul_near (s r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ a b : ℝ, |a - s| < δ → |b - r| < δ → |a * b - s * r| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (continuous_mul.continuousAt (x := ((s, r) : ℝ × ℝ))) ε hε
  refine ⟨δ, hδ, fun a b ha hb => ?_⟩
  exact h (x := (a, b)) (by rw [Prod.dist_eq]; exact max_lt ha hb)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- A property of a placed disk which is coupled with the fan (depth, precision, disk with seeds, frame, sample). -/
abbrev Extra (Z : Type) := ℕ → ℝ → (x : FanInput) → Frame x.1 → Z → Prop

/-- `FanFull` with one more property of the SAME frame. -/
def FullWith (Φ : FanSpace T Z) (X : Extra Z) (d : ℕ) (ε : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∃ F : Frame x.1, I01.joinedDisk x.1.2 = some F.cap ∧ SpatialNear ε ∅ F (Φ.rooted z []) ∧ AreaNear ε ∅ F (Φ.rooted z []) ∧
    CallersNear Φ none d ε x F z ∧ X d ε x F z

theorem fullWith_of {Φ : FanSpace T Z} {d ε x z} (h : FanFull Φ d ε x z) : FullWith Φ (fun _ _ _ _ _ => True) d ε x z := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  exact ⟨F, h1, h2, h3, h4, trivial⟩

/-- What is needed of one sample of the fan. -/
def GoodFan (Φ : FanSpace T Z) (z : Z) : Prop :=
  RegularDisk (T.disk (Φ.node z [])) ∧ (∀ a, 0 < Φ.size z a) ∧ ∀ a, MapsTo (Φ.view z a) (closedBall 0 1) (closedBall 0 1)

theorem rooted_eq {Φ : FanSpace T Z} (h0 : Φ.start = none) (z : Z) :
    Φ.rooted z [] = P495.rerootDisk (T.disk (Φ.node z [])) (-Φ.marks z [] 0) := by
  have : Φ.Fresh z [] := by
    refine ⟨?_, fun _ => h0⟩
    change (startRim Φ.start).birth = []
    rw [h0]; rfl
  unfold FanSpace.rooted
  rw [ite_eq_left this]
  rfl

/-- The closure map of one side. -/
def shutOf (E : Sphere ≃ₜ Sphere) : S08.SphereClosureMap :=
  ⟨fun w => E (OnePoint.some w.1), E.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)⟩

theorem shutOf_ext (E : Sphere ≃ₜ Sphere) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    S08.closureExtension (shutOf E) w = E (OnePoint.some w) := by
  unfold S08.closureExtension; rw [dite_eq_left hw]; rfl

theorem range_shutOf (E : Sphere ≃ₜ Sphere) : range (shutOf E) = E '' closedDisc := by
  ext z; constructor
  · rintro ⟨w, rfl⟩; exact ⟨_, ⟨w.1, w.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩

/-- One term of the sequence, at the precision `η`. -/
def Term (Φ : FanSpace T Z) (X : Extra Z) (zz : Bool → Z) (E : Bool → Sphere ≃ₜ Sphere) (v : I01.PalmSample × P191.CutCode × (Bool → I01.Seeds))
    (η : ℝ) (H : ST1.FlagSphere (ST1.representative v.1.2.1.1.1).1.val ≃ₜ Sphere) : Prop :=
  ∃ (b : Bool) (m : S09.SourceLoop ⟨ST4.size v.1.1, v.1.2.1.1⟩)
    (e : S03.TutteSide (ST1.representative v.1.2.1.1.1) ≃ S03.RingDart v.2.1.2.2.1 v.2.1.2.2.2) (F : ∀ side, Frame (codeDisk v.2.1 side)),
    CutDarts ⟨⟨ST4.size v.1.1, v.1.2.1.1⟩, m, b⟩ v.1.2.2 v.2.1 e ∧ Links v e ∧ (∀ side, I01.joinedDisk (codeDisk v.2.1 side).2 = some (F side).cap ∧
      ∃ d : ℕ, 1 / η ≤ d ∧ ∃ ε, 0 < ε ∧ ε ≤ η ∧ SpatialNear ε ∅ (F side) (Φ.rooted (zz side) []) ∧
        CallersNear Φ none d ε (codeDisk v.2.1 side, v.2.2 side) (F side) (zz side) ∧ X d ε (codeDisk v.2.1 side, v.2.2 side) (F side) (zz side)) ∧
    Beside (x := ⟨⟨ST4.size v.1.1, v.1.2.1.1⟩, m, b⟩) (c := v.2.1) η e E F H

theorem Beside.mono {η η' : ℝ} (h : η ≤ η') {x : FiniteMarked} {c : P191.CutCode} {e : TutteSide (representative x.1.2.1) ≃ RingDart c.2.2.1 c.2.2.2}
    {E : Bool → Sphere ≃ₜ Sphere} {F : ∀ side, Frame (codeDisk c side)} {H : Source x.1 ≃ₜ Sphere} (hb : Beside η e E F H) :
    Beside η' e E F H := by
  refine ⟨fun u p q => (hb.1 u p q).trans_le h, fun side s s' d h1 h2 => ?_⟩
  obtain ⟨v, hv, p', hp', q, hq⟩ := hb.2 side s s' d h1 h2
  exact ⟨v, hv, p', hp', q, hq.trans_le h⟩

/-- **A sequence of near pairs.** -/
theorem sequence_near {Φ : FanSpace T Z} {X : Extra Z} (h0 : Φ.start = none) {zz : Bool → Z} (hz : ∀ side, GoodFan Φ (zz side)) {r : ℝ} (hr : 0 < r)
    {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {v : ℕ → I01.PalmSample × P191.CutCode × (Bool → I01.Seeds)} (hl : ∀ᶠ j in atTop, Linked (v j))
    (hk : ∀ side, Tendsto (fun j => ((codeDisk (v j).2.1 side).1 : ℝ) / P j) atTop (𝓝 r))
    (hw : ∀ δ > 0, ∀ᶠ j in atTop, ∀ (i : Fin ((v j).2.1.1.1 + (v j).2.1.1.2)) (side : Bool),
      |(wordRank (v j).2.1.2.1 i (!side) : ℝ) / (codeDisk (v j).2.1 side).1 - (i : ℝ) / ((v j).2.1.1.1 + (v j).2.1.1.2 : ℕ)| < δ)
    (hf : ∀ δ > (0 : ℝ), ∀ᶠ j in atTop, ∀ side, ∃ d : ℕ, 1 / δ ≤ d ∧ ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      FullWith Φ X d ε (codeDisk (v j).2.1 side, (v j).2.2 side) (zz side)) :
    ∃ E : Bool → Sphere ≃ₜ Sphere, Welded Φ (r, zz) (fun side => shutOf (E side)) ∧
      ∃ H : ∀ j, ST1.FlagSphere (ST1.representative (v j).1.2.1.1.1).1.val ≃ₜ Sphere,
        (∀ η > 0, ∀ᶠ j in atTop, Term Φ X zz E (v j) η (H j)) ∧ ∀ δ > 0,
        (∀ᶠ j in atTop, ∀ t p p', dist (H j (ST1.flagInclusion _ t p)) (H j (ST1.flagInclusion _ t p')) < δ) ∧
        ∀ (side : Bool) (a : List ℕ), ∀ᶠ j in atTop, ∃ c, I01.finiteCaller (v j).1 (sideAddress side a) = some c ∧
          CallerNear Φ δ (P j) (I01.pairAreaUnit (P j)) r (v j).1.2.1 (H j) (S08.closureExtension (shutOf (E side))) c (zz side) a True := by
  let y : Bool → LoopDisk := fun side => T.disk (Φ.node (zz side) [])
  let m : Bool → ℝ := fun side => -Φ.marks (zz side) [] 0
  have hy : ∀ side, RegularDisk (y side) := fun side => (hz side).1
  obtain ⟨W, hW1, hW2, hW3⟩ := exists_weld (P495.rerootDisk_regular (hy false) (m false)) (P495.rerootDisk_regular (hy true) (m true))
  let E : Bool → Sphere ≃ₜ Sphere := fun side => if side then W else Homeomorph.refl _
  have hro : ∀ side, Φ.rooted (zz side) [] = P495.rerootDisk (y side) (m side) := fun side => rooted_eq h0 _
  have hkinf : ∀ side, Tendsto (fun j => (codeDisk (v j).2.1 side).1) atTop atTop := by
    intro side
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' _ ?_ (hP.const_mul_atTop (half_pos hr))
    filter_upwards [hP.eventually_gt_atTop 0, (hk side).eventually (lt_mem_nhds (half_lt_self hr))] with j h1 h2
    rw [lt_div_iff₀ h1] at h2
    exact h2.le
  have hterm : ∀ η > 0, ∀ᶠ j in atTop, ∃ H, Term Φ X zz E (v j) η H := by
    intro η hη
    obtain ⟨δ, hδ, K, hB⟩ := exists_beside hy m E (fun _ => rfl) hW1 hW2 hW3 hη
    filter_upwards [hf (min δ η) (lt_min hδ hη), hw δ hδ, (hkinf false).eventually_ge_atTop K, (hkinf true).eventually_ge_atTop K, hl]
      with j h1 h2 h3 h4 h8
    choose d hd ε hε0 hε F hF1 hF2 hF3 hF4 hF5 using h1
    have h5 : ∀ side, ε side ≤ δ := fun side => (hε side).trans (min_le_left _ _)
    obtain ⟨b, lo, e, h6, h7⟩ := h8
    obtain ⟨H, hH⟩ := hB ⟨⟨ST4.size (v j).1.1, (v j).1.2.1.1⟩, lo, b⟩ (v j).1.2.2 (v j).2.1 e h6
      (fun side => by cases side; exacts [h3, h4]) h2 F
      (fun side => by rw [← hro]; exact fun i s t ht p hp => ((hF2 side).1 i s t ht p hp).trans_le (h5 side))
      (fun side t => Or.inl fun p q hp hq => (((hF2 side).2.1 t).resolve_right InsideOne.empty p q hp hq).trans_le (h5 side))
    exact ⟨H, b, lo, e, F, h6, h7, fun side => ⟨hF1 side, d side,
      (one_div_le_one_div_of_le (lt_min hδ hη) (min_le_right _ _)).trans (hd side), ε side, hε0 side, (hε side).trans (min_le_right _ _), hF2 side, hF4 side, hF5 side⟩, hH⟩
  obtain ⟨H, hH⟩ := diagonal (H := fun j => ST1.FlagSphere (ST1.representative (v j).1.2.1.1.1).1.val ≃ₜ Sphere)
    (fun j => P266.flagSphere_sphere _) (R := fun j η H => 0 < η ∧ Term Φ X zz E (v j) η H)
    (fun j η η' H h ⟨h4, b, lo, e, F', h0, h1, h2, h3⟩ => ⟨h4.trans_le h, b, lo, e, F', h0, h1, fun side => ⟨(h2 side).1, by
      obtain ⟨d, h5, ε, h6, h7, h8⟩ := (h2 side).2
      exact ⟨d, (one_div_le_one_div_of_le h4 h).trans h5, ε, h6, h7.trans h, h8⟩⟩, h3.mono h⟩)
    (fun η hη => (hterm η hη).mono fun j ⟨H, h⟩ => ⟨H, hη, h⟩)
  have hid : (Homeomorph.refl Sphere) '' closedDisc = closedDisc := image_id _
  refine ⟨E, ⟨?_, ?_, ?_, ?_, fun t => ?_⟩, H, fun η hη => (hH η hη).mono fun j h => h.2, fun δ hδ => ⟨?_, fun side a => ?_⟩⟩
  · exact fun u w h => Subtype.ext (OnePoint.coe_injective h)
  · exact fun u w h => Subtype.ext (OnePoint.coe_injective (W.injective h))
  · rw [range_shutOf, range_shutOf]
    change (Homeomorph.refl Sphere) '' closedDisc ∪ W '' closedDisc = univ
    rw [hW1, hid, ball_or_sphere]
    refine eq_univ_of_forall fun z => ?_
    by_cases h : z ∈ OnePoint.some '' ball (0 : ℂ) 1
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · rw [range_shutOf, range_shutOf]
    change (Homeomorph.refl Sphere) '' closedDisc ∩ W '' closedDisc = _
    have h1 : S08.closureExtension (shutOf (E false)) '' sphere (0 : ℂ) 1 = OnePoint.some '' sphere (0 : ℂ) 1 :=
      image_congr fun w hw => shutOf_ext _ (sphere_subset_closedBall hw)
    rw [hW1, hid, h1, ball_or_sphere]
    ext z; constructor
    · rintro ⟨h2 | h2, h3⟩
      · exact absurd h2 h3
      · exact h2
    · intro h2
      refine ⟨Or.inr h2, ?_⟩
      rintro ⟨w, hw, rfl⟩
      obtain ⟨u, hu, e⟩ := h2
      rw [← OnePoint.coe_injective e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hw
      exact lt_irrefl _ hw
  · change S08.closureExtension (shutOf (E false)) ((Φ.rooted (zz false) []).label t) =
      S08.closureExtension (shutOf (E true)) ((Φ.rooted (zz true) []).label (-t))
    rw [hro, hro, shutOf_ext, shutOf_ext]
    · exact (hW3 t).symm
    · rw [mem_closedBall_zero_iff, label_norm (P495.rerootDisk_regular (hy true) (m true))]
    · rw [mem_closedBall_zero_iff, label_norm (P495.rerootDisk_regular (hy false) (m false))]
  · filter_upwards [hH δ hδ] with j ⟨_, _, _, _, _, _, _, _, h⟩ using h.1
  · -- numbers
    set s := Φ.size (zz side) a with hs
    set A := (T.disk (Φ.node (zz side) a)).totalArea with hA
    have hspos : 0 < s := (hz side).2.1 a
    obtain ⟨δ₁, hδ₁, hm1⟩ := mul_near s r hδ
    obtain ⟨δ₂, hδ₂, hm2⟩ := mul_near (s ^ 2 * A) (r ^ 2) hδ
    obtain ⟨δ₃, hδ₃, hm3⟩ := uniform (f := E side) (show 0 < δ / 4 by positivity)
    obtain ⟨η, hη, g1, g2, g3, g4, g5, g6⟩ : ∃ η > 0, η < δ / 4 ∧ η < δ₁ ∧ η < δ₂ ∧ η < δ₃ ∧ η < s ∧ η < 1 / ((a.length : ℝ) + a.sum + 1) := by
      obtain ⟨η, h1, h2⟩ := exists_between (show 0 < min (δ / 4) (min δ₁ (min δ₂ (min δ₃ (min s (1 / ((a.length : ℝ) + a.sum + 1)))))) by positivity)
      simp only [lt_min_iff] at h2
      exact ⟨η, h1, h2⟩
    have hη' : (a.length : ℝ) + a.sum + 1 < 1 / η := by
      rw [lt_div_iff₀ hη]; rwa [lt_div_iff₀ (by positivity), mul_comm] at g6
    filter_upwards [hH η hη, Metric.tendsto_nhds.1 (hk side) δ₁ hδ₁, Metric.tendsto_nhds.1 (unit_ratio hP hr (hk side)) δ₂ hδ₂,
      (hkinf side).eventually_ge_atTop 2] with j h10 h11 h12 h13
    obtain ⟨-, b, lo, e, F, -, h1, h2, h3⟩ := h10
    obtain ⟨hJF, d, hd, ε, hε0, hε, -, h2, -⟩ := h2 side
    have h5 : a.length < d := by
      have : (a.length : ℝ) < d := by linarith [(Nat.cast_nonneg a.sum : (0 : ℝ) ≤ a.sum)]
      exact_mod_cast this
    have hηε : 1 / η ≤ 1 / ε := one_div_le_one_div_of_le hε0 hε
    have h4 : ∀ i ∈ a, (i : ℝ) < 1 / ε := fun i hi => by
      have : (i : ℝ) ≤ a.sum := by exact_mod_cast List.le_sum_of_mem hi
      linarith [(Nat.cast_nonneg a.length : (0 : ℝ) ≤ a.length)]
    obtain ⟨c', h14, h15⟩ := h2 a h5.le h4
    have hn := h15
    obtain ⟨n1, n2, n3, -⟩ := h15
    have hk0 : (0 : ℝ) < (codeDisk (v j).2.1 side).1 := by exact_mod_cast (by omega : 0 < (codeDisk (v j).2.1 side).1)
    rw [one_mul] at n1 n2
    have h0' : 0 < c'.disk.filling.1 := by
      by_contra h
      have : c'.disk.filling.1 = 0 := by omega
      rw [this, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos hspos] at n1
      linarith
    obtain ⟨J, hJ, h16⟩ := h1 side (by omega)
    obtain rfl : J = (F side).cap := Option.some.inj (hJ.symm.trans hJF)
    obtain ⟨c, h17, h18, h19, h20'⟩ := h16 a c' h14 h0'
    refine ⟨c, h17, ?_⟩
    have hfil : c.disk.filling = c'.disk.filling := h19.1.choose
    have hn' : CallerNear Φ ε (codeDisk (v j).2.1 side).1 (areaUnit (codeDisk (v j).2.1 side).1) 1 (seeded (F side).cap ((v j).2.2 side))
        (F side).place OnePoint.some c' (zz side) a True := by
      have : (a.length < d) = True := eq_true h5
      rw [this] at hn; exact hn
    refine caller_transfer hε0 (by linarith) h19 h20' h18 hn' ?_ ?_ ?_
    · have := hm1 _ _ (n1.trans (by linarith)) h11
      rw [hfil, mul_comm r s]
      rwa [div_mul_div_cancel₀ hk0.ne'] at this
    · have hu : areaUnit (codeDisk (v j).2.1 side).1 ≠ 0 := by
        unfold areaUnit S03.v
        have : 0 < Real.log (codeDisk (v j).2.1 side).1 := Real.log_pos (by exact_mod_cast (by omega : 1 < (codeDisk (v j).2.1 side).1))
        have := Real.pi_pos
        positivity
      have := hm2 _ _ (n2.trans (by linarith)) h12
      rw [hfil]
      have e1 : areaUnit (codeDisk (v j).2.1 side).1 * S03.diskVolume c'.disk.filling.2 *
          (I01.pairAreaUnit (P j) / areaUnit (codeDisk (v j).2.1 side).1) = I01.pairAreaUnit (P j) * S03.diskVolume c'.disk.filling.2 := by
        field_simp
      rw [e1] at this
      rwa [show (r * s) ^ 2 * A = s ^ 2 * A * r ^ 2 by ring]
    · intro p hp
      obtain ⟨w, hw, h20⟩ := cell_near (h3.mono g1.le) hfil h19.1.choose_spec (by rw [hfil]; exact h0') ((hz side).2.2 a) n3
        (fun u v h => hm3 u v (h.trans (by linarith))) (emb := S08.closureExtension (shutOf (E side))) (fun w hw => shutOf_ext _ hw) p hp
      exact ⟨w, hw, by linarith⟩

end CriticalFK.P660
#print axioms CriticalFK.P660.sequence_near
