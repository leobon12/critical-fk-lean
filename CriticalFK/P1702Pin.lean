import CriticalFK.P1702Label
import CriticalFK.P1378

/-! P1702: the pins of `P1378.pinned_dense` with their place: near the fraction `θ` of the blue perimeter the finite central ring is near the
point of the blue disk with boundary label `θ`, counted from the root. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1702
open S48 I01 P660 P1378 P1637

section pin
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- Labels of the rooted disk. -/
theorem turn_label {d : LoopDisk} (hd : RegularDisk d) (u t : ℝ) : (turn u d).label t = d.label (u + t) :=
  P114.label_add zero_lt_one hd.2.1 (mem_sphere_zero_iff_norm.1 hd.1) u t

/-- The entry `n` of the root list, on a cell which still has it. -/
theorem place_label {z : Z} (h0 : Φ.start = none) (hs : ∀ a, GoodStep T (Φ.node z a)) (hg : P913.SampleGood Φ z) {a : List ℕ} {n : ℕ}
    (h1 : (Φ.rim z a).birth = []) (h4 : Φ.marks z [] (n + 1) ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi) :
    (Φ.rooted z []).label (placeAt Φ z [] n) =
      Φ.view z a ((T.disk (Φ.node z a)).label ((Φ.rim z a).own (Φ.marks z [] (n + 1)))) := by
  have hb : (Φ.rim z []).birth = [] := by change (startRim Φ.start).birth = _; rw [h0]; rfl
  have hF : Φ.Fresh z [] := ⟨hb, fun _ => h0⟩
  have hd : RegularDisk (T.disk (Φ.node z [])) := (hs []).1.1
  have e : placeAt Φ z [] n = Φ.marks z [] (n + 1) + Φ.marks z [] 0 - ⌊Φ.marks z [] (n + 1) + Φ.marks z [] 0⌋ := by
    unfold placeAt entryAt
    rw [ite_eq_left hF, hb]; rfl
  unfold FanSpace.rooted
  rw [ite_eq_left hF, turn_label hd, e]
  have e2 : -Φ.marks z [] 0 + (Φ.marks z [] (n + 1) + Φ.marks z [] 0 - ⌊Φ.marks z [] (n + 1) + Φ.marks z [] 0⌋) =
      Φ.marks z [] (n + 1) + ((-⌊Φ.marks z [] (n + 1) + Φ.marks z [] 0⌋ : ℤ) : ℝ) := by push_cast; ring
  rw [e2, label_shift]
  exact (window_label h0 hg hF a h1).2 _ h4

/-- **Pins with their place.** -/
theorem label_pinned {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
    {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} (h0 : Φ.start = none) (hz : Fine Φ (q.2 false))
    (hg : P913.SampleGood Φ (q.2 false)) (hp : PlacedAt Φ P x q e H) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ Ioo u v, Pinned x H ε θ (S08.closureExtension (e false) ((Φ.rooted (q.2 false) []).label θ)) := by
  set z := q.2 false with hzd
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (e false).continuous) (ε / 2) (half_pos hε)
  obtain ⟨a, n, h1, h2, h3, h4⟩ := small_place h0 hz hu huv hv hδ
  set w0 := (T.disk (Φ.node z a)).label ((Φ.rim z a).own (Φ.marks z [] (n + 1))) with hw0
  have hw0m : w0 ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (label_norm (hz.step a).1.1 _))
  have hwin : (Φ.rooted z []).label (placeAt Φ z [] n) = Φ.view z a w0 := place_label h0 hz.step hg h1 h4
  have hmaps : MapsTo (Φ.view z a) (closedBall 0 1) (closedBall 0 1) := view_maps hz.step a []
  have hsmall : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1,
      dist (S08.closureExtension (e false) (Φ.view z a w)) (S08.closureExtension (e false) (Φ.view z a w')) < ε / 2 := by
    intro w hw w' hw'
    unfold S08.closureExtension
    rw [dite_eq_left (hmaps hw), dite_eq_left (hmaps hw')]
    exact hcont ((dist_le_diam_of_mem (isBounded_closedBall.subset hmaps.image_subset) (mem_image_of_mem _ hw)
      (mem_image_of_mem _ hw')).trans_lt h2)
  refine ⟨_, h3, fun γ hγ => ?_⟩
  rw [hwin]
  set η := min (min γ (ε / 2)) (1 / ((n : ℝ) + 2)) with hη
  have hη0 : 0 < η := lt_min (lt_min hγ (half_pos hε)) (by positivity)
  have hn : (n : ℝ) < 1 / η := by
    have : (n : ℝ) + 2 ≤ 1 / η := by
      rw [le_div_iff₀ hη0]
      calc ((n : ℝ) + 2) * η ≤ (n + 2) * (1 / (n + 2)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 := by field_simp
    linarith
  have hall : ∀ᶠ j in atTop, ∀ b ∈ a.inits.toFinset, ∃ c, finiteCaller (x j) (sideAddress false b) = some c ∧
      CallerNear Φ η (P j) (pairAreaUnit (P j)) q.1 (x j).2.1 (H j) (S08.closureExtension (e false)) c z b True :=
    (Filter.eventually_all_finset _).2 fun b _ => (hp η hη0).2 false b
  have hstart : ∀ b, (Φ.rim z b).birth = [] → (Φ.marks z [] (n + 1) ∈ Ioo (Φ.rim z b).lo (Φ.rim z b).hi) → ∀ j c,
      EntryNear Φ η (x j).2.1 c z b n → ∃ t, c.targetAt (x j).2.1 n = some t ∧ t ∈ c.disk.boundary ∧
        |(c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 - placeAt Φ z b n| < η := by
    intro b hb hm j c hc
    have ee : entryAt Φ z b n = Φ.marks z [] (n + 1) := by unfold entryAt; rw [hb]
    obtain ⟨t, k1, k2⟩ := hc fun _ => by rw [ee, h0]; exact hz.side.marks.1 [] (n + 1)
    rw [ee, ite_eq_left hm] at k2
    exact ⟨t, k1, k2⟩
  have hroot : (Φ.rim z []) = Rim.whole [] := by change startRim Φ.start = _; rw [h0]; rfl
  filter_upwards [hall] with j hj
  have hj : ∀ b, b <+: a → _ := fun b hb => hj b (List.mem_toFinset.2 ((List.mem_inits _ _).2 hb))
  obtain ⟨c0, a1, a2⟩ := hj [] List.nil_prefix
  obtain ⟨c, b1, b2⟩ := hj a List.prefix_rfl
  obtain ⟨k1, k2⟩ := same_list a1 a (fun b hb hb0 c hc => by
    obtain ⟨c', d1, d2⟩ := hj b hb
    obtain rfl := Option.some.inj (d1.symm.trans hc)
    rw [d2.2.2.2.1]
    refine decide_eq_false fun hf => hb0 ?_
    exact hf.1.symm.trans (birth_above h1 b hb)) c b1
  obtain ⟨t, t1, t2, t3⟩ := hstart [] (by rw [hroot]; rfl) (by rw [hroot]; exact hz.side.marks.1 [] (n + 1)) j c0
    (a2.2.2.2.2.2.2.2.2.1 n hn)
  obtain ⟨t', s1, s2, -⟩ := hstart a h1 h4 j c (b2.2.2.2.2.2.2.2.2.1 n hn)
  rw [target_same k1 k2, t1] at s1
  obtain rfl := Option.some.inj s1
  have hK : c0.disk.filling.1 = palmBlue (x j) := P1178.blue_perimeter a1
  rw [hK] at t3
  refine ⟨c0.disk.boundary.idxOf t, t3.trans_le ((min_le_left _ _).trans (min_le_left _ _)), fun lo hi l1 l2 => ?_⟩
  obtain ⟨p, p1, p2⟩ := ring_touch a1 c.disk t2 s2 l1 l2
  obtain ⟨w, w1, w2⟩ := b2.2.2.1 p p2
  refine ⟨p, p1, ?_⟩
  have m1 := hsmall w w1 w0 hw0m
  have m2 := w2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  linarith [dist_triangle (H j p) (S08.closureExtension (e false) (Φ.view z a w)) (S08.closureExtension (e false) (Φ.view z a w0))]

end pin

section ready
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- The pins at one good sample. -/
theorem Ready.pinned (h : Ready Φ x q e y) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ Ioo u v, Pinned (fun j => x.primary.finite j y) (fun j => x.primary.placement y j) ε θ
      (S08.closureExtension (e y false) ((Φ.rooted ((q y).2.2 false) []).label θ)) :=
  label_pinned h.start (h.fine false) (h.good false) h.seen.2.2.2.2.1 hu huv hv hε

end ready
end CriticalFK.P1702
#print axioms CriticalFK.P1702.Ready.pinned
