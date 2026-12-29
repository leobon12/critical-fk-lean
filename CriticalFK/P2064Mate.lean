import CriticalFK.P2011Plan
import CriticalFK.P1929Unique
import CriticalFK.P953Root
import CriticalFK.P1172Points
import CriticalFK.P1350
import CriticalFK.P481Cap

/-! P2064: ONE drawn main exploration beside the root caller of the capped disk in the frame of its fan (`Mate`). The darts are compared through the common disk:
`ChartFor` identifies the darts of the drawing with those of the cut, `SeenAt` with the root caller of the mixed pair, `Links` with the capped disk; the places by
`SeenAt.close`, `Settles`, `Beside`. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2064
open I01 P579 P1491 S48 P2011 S03

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The body of `P1491.LabelFine` for a given caller. -/
def LabelsAt (Φ : FanSpace T Z) (z : Z) (η : ℝ) {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))
    (g : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) (K : ℕ) : Prop :=
  ∀ (i : ℕ) st (o : F14.Occurrence), P660.stateOf x c i = some st →
    (i : ℝ) ≤ ((Φ.path z []).1.toReal - η) * F05.peelingTime K → o.Valid st.frame.lengths.left st.frame.lengths.right →
    ∃ (t : ℝ≥0) (post : Bool) (h : ℝ), (t : ℝ≥0∞) < (Φ.path z []).1 ∧ (post = false → 0 < t) ∧ 0 ≤ h ∧
      h ≤ S09.stateHeight (Φ.path z []) (S08.continuumSide o.side) t post ∧ |(i : ℝ) / F05.peelingTime K - t| < η ∧
      |(o.height : ℝ) / K - h| < η ∧
      |(st.frame.lengths.get o.side : ℝ) / K - S09.stateHeight (Φ.path z []) (S08.continuumSide o.side) t post| < η ∧
      ∀ s, sideNumber s = occNumber st.frame o → ∀ p ∈ P1172.sideCell _ s,
        dist (g p) (OnePoint.some (S09.Bstate (T.branch (Φ.node z [])) (S08.continuumSide o.side) t post h)) < η

/-- The exploration of the disk `D` with split `b` and word `w`, drawn by `u` in the chart `h`, beside a caller in the frame of the fan `z`. -/
def Mate (Φ : FanSpace T Z) (z : Z) (e : ST3.Sphere → ST1.Sphere) (n : ℕ) (η ε : ℝ) {N : ℕ+} {M : ST1.Decorated N} (D : S08.Filling) (b : S08.SideLengths)
    (w : List F14.Step) (u : DiskDart D.2 → TutteSide M) (h : ST1.FlagSphere M.1.val → ST1.Sphere) : Prop :=
  ∃ (k : ℕ) (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (r : DiskDart D.2 ≃ DiskDart c.disk.filling.2)
    (g : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere),
    P656.CallerValid c ∧ S48.IsReroot D c.disk.filling c.sourceIndex r ∧ callerSplit x c = b ∧ callerSteps x c = w ∧
    (∀ a, ∃ p ∈ tutteSideTrace M (u a), ∃ p' ∈ P1172.sideCell _ (c.disk.dart (r a)), dist (h p) (e (g p')) < ε) ∧
    P1172.DartFine _ x c g D.1 (Φ.path z []).1.toReal (P1172.modulus Φ z [] n) (1 / ((n : ℝ) + 1)) ∧
    LabelsAt Φ z η x c g D.1 ∧
    (∀ i : ℕ, (i : ℝ) < 1 / η → ∃ d, (callerChildren x c)[i]? = some d ∧ |(d.disk.filling.1 : ℝ) / D.1 - Φ.size z [i]| < η) ∧
    PathNearLate η D.1 b w (Φ.path z [])

theorem reroot_cast {D A B : S08.Filling} (h : A = B) {i : ℕ} {r : DiskDart D.2 ≃ DiskDart A.2} (hr : S48.IsReroot D A i r) :
    ∃ r' : DiskDart D.2 ≃ DiskDart B.2, S48.IsReroot D B i r' ∧ ∀ a, r' a = h ▸ r a := by
  subst h; exact ⟨r, hr, fun _ => rfl⟩

theorem trace_nonempty {n : ℕ+} {M : ST1.Decorated n} (d : TutteSide M) : (tutteSideTrace M d).Nonempty := by
  cases d with
  | inl t => exact ⟨_, ST1.triangleCorner 0, by simp [ST1.barycentric, ST1.triangleCorner], rfl⟩
  | inr q => exact ⟨_, Or.inl ⟨ST1.triangleCorner 1, by simp only [ST1.barycentric, ST1.triangleCorner]; split_ifs <;> simp_all, rfl⟩⟩

theorem caller_split {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : P656.CallerValid c) {t : ℕ}
    (ht : 1 ≤ t ∧ t < c.disk.filling.1) (h : c.target x = c.disk.boundary[(c.sourceIndex + t) % c.disk.filling.1]?) :
    callerSplit x c = ⟨t - 1, c.disk.filling.1 - 1 - t⟩ := by
  have hl := P656.boundary_length c.disk
  have hn := P656.boundary_nodup c.disk hc.1
  have hs : c.sourceIndex < c.disk.filling.1 := hc.2.2.resolve_right (by omega)
  have hm : (c.sourceIndex + t) % c.disk.filling.1 < c.disk.boundary.length := by rw [hl]; exact Nat.mod_lt _ (by omega)
  unfold callerSplit
  rw [h, List.getElem?_eq_getElem hm, Option.getD_some, hn.idxOf_getElem _ hm]
  have h1 := P953.frameAt_lengths c.disk.boundary (s := c.sourceIndex) (t := t) (by omega) (by omega) (by omega)
  rw [hl] at h1
  exact h1

/-- An identification of a disk with itself which keeps the active slot is the identity. -/
theorem auto_id {D : S08.Filling} (hD : 0 < D.1) (e : DiskDart D.2 ≃ DiskDart D.2) (h1 : ∀ a, e (diskFlip D.2 a) = diskFlip D.2 (e a))
    (h2 : ∀ a, e (diskNext D.2 a) = diskNext D.2 (e a)) (h3 : (boundaryDart D.2 0).map e = boundaryDart D.2 0) (a) : e a = a := by
  obtain ⟨r, hr⟩ := P487.bd_exists D.2 hD 0
  rw [hr] at h3
  refine P1929.disk_ind (S := fun a => e a = a) hr (Option.some.inj h3) (fun a ha => ?_) (fun a ha => ?_) a
  · rw [h2, ha]
  · rw [h1, ha]

/-- The drawing beside the root caller of the mixed pair. -/
theorem seen_dart {κ : ℝ} {red : Bool} {k : ℕ} {M : ST1.F (ST4.size k)} {m m' : ST1.MarkTriple (ST1.representative M).1.val} {u u' : Seeds}
    {t t' : ST1.Flag (ST4.size k)} {y : TargetedSample} (hs : SeenAt κ red k M m m' u u' t t' y) {J : JoinedDisk y.main.1 y.main.2}
    {h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere} (hc : ChartFor red (palm k M m' u' t') y J h) :
    ∃ (c : FanCaller (ST1.representative M)) (r : DiskDart y.main.2 ≃ DiskDart c.disk.filling.2),
      finiteCaller (palm k M m u t) (sideAddress red []) = some c ∧ S48.IsReroot y.main c.disk.filling c.sourceIndex r ∧
      callerSplit (k := k) (⟨M, m⟩, u) c = splitAt y.trace y.target ∧ callerSteps (k := k) (⟨M, m⟩, u) c = wordOf y.trace ∧
      ∀ a, ∃ p ∈ tutteSideTrace _ ((Coloured.interiorAt red J).dart a), ∃ p' ∈ tutteSideTrace _ (c.disk.dart (r a)),
        dist (h p) (ST4.uniformization (ST1.representative M).1 m p') < κ := by
  obtain ⟨hclose, htar, c, q, hfin, hq, hmain, ⟨r, hr, hd⟩, ht, -, hw⟩ := hs
  obtain ⟨q', hq', e, he1, he2, he3, -, -, he4⟩ := hc.disk
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  have hv := P1350.finite_valid _ _ hfin
  obtain ⟨T₀, coins, x₀, s1, s2, s3, l1, l2⟩ := y
  dsimp only at *
  subst hmain
  have hid := auto_id (D := (cutSide red q).filling) (by omega) e he1 he2 he3
  have hK : c.disk.filling.1 = (cutSide red q).filling.1 := hr.1.symm
  refine ⟨c, r, hfin, hr, ?_, hw.symm, fun a => ?_⟩
  · rw [caller_split (x := (⟨M, m⟩, u)) hv (t := x₀) (by rw [hK]; exact htar) (by rw [hK]; exact ht), hK]; rfl
  · obtain ⟨p, hp⟩ := trace_nonempty ((Coloured.interiorAt red J).dart a)
    obtain ⟨p', hp', h1⟩ := (he4 a).le ⟨p, hp, rfl⟩
    have h2 : (cutSide red q).dart (e a) = c.disk.dart (r a) := (congrArg _ (hid a)).trans (hd a)
    have hp' : p' ∈ tutteSideTrace (ST1.representative M) ((cutSide red q).dart (e a)) := hp'
    rw [h2] at hp'
    refine ⟨p, hp, p', hp', ?_⟩
    rw [← h1, dist_comm]
    exact hclose p'

/-- The root caller of the mixed pair beside the root caller of the capped disk. -/
theorem term_dart {Φ : FanSpace T Z} {X : P660.Extra Z} {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)} {η : ℝ}
    {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (h : P660.Term Φ X zz E (x, w) η H) (red : Bool)
    (hp : 0 < (codeDisk w.1 red).1) {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : finiteCaller x (sideAddress red []) = some c)
    {D : S08.Filling} {r : DiskDart D.2 ≃ DiskDart c.disk.filling.2} (hr : S48.IsReroot D c.disk.filling c.sourceIndex r) :
    ∃ (F : Frame (codeDisk w.1 red)) (c' : FanCaller (ST1.representative F.cap.sample.1)) (r' : DiskDart D.2 ≃ DiskDart c'.disk.filling.2) (d : ℕ) (ε : ℝ),
      capFan F.cap (w.2 red) [] = some c' ∧ P656.CallerValid (x := seeded F.cap (w.2 red)) c' ∧ (codeDisk w.1 red).1 = D.1 ∧
      S48.IsReroot D c'.disk.filling c'.sourceIndex r' ∧ callerSplit x.2.1 c = callerSplit (seeded F.cap (w.2 red)) c' ∧
      callerSteps x.2.1 c = callerSteps (seeded F.cap (w.2 red)) c' ∧ 1 / η ≤ d ∧ 0 < ε ∧ ε ≤ η ∧
      CallersNear Φ none d ε (codeDisk w.1 red, w.2 red) F (zz red) ∧ X d ε (codeDisk w.1 red, w.2 red) F (zz red) ∧
      ∀ a, ∀ p ∈ tutteSideTrace _ (c.disk.dart (r a)), ∃ q ∈ P1172.sideCell _ (c'.disk.dart (r' a)), ∃ p',
        dist (H p) (E red p') < 3 * η ∧ dist p' (F.place q) < 2 * η := by
  obtain ⟨b, lo, e, F, hcut, hL, hF, hB⟩ := h
  obtain ⟨hJ, d, hd, ε, hε0, hε, hS, hC, hX⟩ := hF red
  obtain ⟨J, hJ', hL'⟩ := hL red hp
  obtain rfl : J = (F red).cap := Option.some.inj (hJ'.symm.trans hJ)
  have h1 : capFan (F red).cap (w.2 red) [] = some (freshCaller (seeded (F red).cap (w.2 red)) (F red).cap.interior true) := rfl
  obtain ⟨c₁, h2, -, ⟨⟨hf, hd'⟩, hs, -, -, hsp, hst, -, -⟩, -⟩ := hL' [] _ h1 hp
  obtain rfl : c₁ = c := Option.some.inj (h2.symm.trans hc)
  set c' := freshCaller (seeded (F red).cap (w.2 red)) (F red).cap.interior true with hc'
  obtain ⟨r', hr', hrr⟩ := reroot_cast hf hr
  have hinj : Function.Injective c'.disk.dart := (F red).cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  refine ⟨F red, c', r', d, ε, h1, P656.fresh_valid _ hinj true, hr'.1.symm, by rw [← hs]; exact hr', hsp, hst, hd, hε0, hε, hC, hX, fun a p hpa => ?_⟩
  obtain ⟨δ, h3, h4⟩ := hd' (r a)
  rw [← hrr a] at h4
  obtain ⟨v, hv, p', hp', q, hq⟩ := hB.2 red _ _ δ h3 h4
  obtain ⟨q', hq', h5⟩ := P1172.near_trace P481.CapSphere_of hε0 hS.2.1 (d := c'.disk.dart (r' a)) ⟨r' a, rfl⟩ hp'
  obtain ⟨u, q₁, rfl, ρ, ρ', hρ⟩ := P660.trace_touch _ hv hpa
  refine ⟨q', hq', (F red).place p', ?_, h5.trans_le (by linarith)⟩
  have h6 := hB.1 u q₁ ρ
  have h7 := hB.1 v ρ' q
  rw [← hρ] at h7
  have := dist_triangle4 (H (ST1.flagInclusion _ u q₁)) (H (ST1.flagInclusion _ u ρ)) (H (ST1.flagInclusion _ v q)) (E red ((F red).place p'))
  linarith

/-- One sample. -/
theorem mate_one {Φ : FanSpace T Z} {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {m : ST1.Sphere ≃ₜ ST1.Sphere} {red : Bool} {x : PalmSample}
    {w : PalmSample × TargetedSample} {κ : ℝ} (hs : Seen κ red x w) {J : JoinedDisk w.2.main.1 w.2.main.2}
    {h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere} (hch : ChartFor red w.1 w.2 J h) {H : Place x} {v : P191.CutCode × (Bool → Seeds)}
    (hv : 0 < (codeDisk v.1 red).1) {n : ℕ} {η η' ε δ₁ δ₂ : ℝ} (hη' : 0 < η') (hT : P660.Term Φ (Both Φ) zz E (x, v) η' H)
    (h1 : ∀ p, dist (zPlace x p) (m (H p)) < ε / 8) (hκ : κ < ε / 8) (hm₁ : ∀ p q, dist p q < δ₁ → dist (m p) (m q) < ε / 8)
    (hm₂ : ∀ p q, dist p q < δ₂ → dist (m (E red p)) (m (E red q)) < ε / 8) (a1 : 3 * η' ≤ δ₁) (a2 : 2 * η' ≤ δ₂) (a3 : η' ≤ η)
    (a4 : 2 < 1 / η') (a5 : (n : ℝ) < 1 / η') : Mate Φ (zz red) (fun p => m (E red p)) n η ε w.2.main (splitAt w.2.trace w.2.target) (wordOf w.2.trace)
      (Coloured.interiorAt red J).dart h := by
  obtain ⟨k, M, m₀, m', u, u', t, t', y, rfl, rfl, hs⟩ := hs
  obtain ⟨c, r, b1, b2, b3, b4, b5⟩ := seen_dart hs hch
  obtain ⟨F, c', r', d, ε', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, ⟨c11, c12⟩, c13⟩ := term_dart hT red hv b1 b2
  have hη1 : 1 / η' ≤ 1 / ε' := one_div_le_one_div_of_le c8 c9
  have hη2 : 1 / η ≤ 1 / η' := one_div_le_one_div_of_le hη' a3
  have hd : (2:ℝ) < d := a4.trans_le c7
  have hd' : 2 < d := by exact_mod_cast hd
  have hD : c'.disk.filling.1 = y.main.1 := c4.1.symm
  refine ⟨_, seeded F.cap (v.2 red), c', r', fun p => F.place p, c2, c4, c5.symm.trans b3, c6.symm.trans b4, fun a => ?_, ?_, ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨p, hp, p₁, hp₁, e1⟩ := b5 a
    obtain ⟨q, hq, p₂, e2, e3⟩ := c13 a p₁ hp₁
    refine ⟨p, hp, q, hq, ?_⟩
    have e4 := h1 p₁
    have e5 := hm₁ _ _ (e2.trans_le a1)
    have e6 := hm₂ _ _ (e3.trans_le a2)
    have e7 := dist_triangle4 (h p) (zPlace (palm k M m₀ u t) p₁) (m (H p₁)) (m (E red p₂))
    have e8 := dist_triangle (h p) (m (E red p₂)) (m (E red (F.place q)))
    have e9 : dist (h p) (zPlace (palm k M m₀ u t) p₁) < κ := e1
    dsimp only
    linarith [dist_nonneg.trans_lt e4]
  · obtain ⟨c'', f1, f2⟩ := c11 [] (by simp; omega) (by simp) n (a5.trans_le hη1)
    obtain rfl : c'' = c' := Option.some.inj (f1.symm.trans c1)
    rw [hD] at f2; exact f2
  · obtain ⟨c'', f1, f2⟩ := labelFine_mono (d := d) (c9.trans a3) hv c12
    obtain rfl : c'' = c' := Option.some.inj (f1.symm.trans c1)
    change LabelsAt Φ (zz red) η (seeded F.cap (v.2 red)) c'' (fun p => F.place p) y.main.1
    rw [← c3]; exact f2
  · obtain ⟨c'', f1, f2, -⟩ := c10 [i] (by simp; omega) (by intro i' hi'; rw [List.mem_singleton] at hi'; subst hi'; exact hi.trans_le (hη2.trans hη1))
    dsimp only at f2
    have c3' : ((codeDisk v.1 red).1 : ℝ) = y.main.1 := congrArg _ c3
    rw [one_mul, c3'] at f2
    refine ⟨c'', ?_, f2.trans_le (c9.trans a3)⟩
    obtain ⟨g, g1, g2⟩ := Option.bind_eq_some_iff.1 (show ((callerChildren (seeded F.cap (v.2 red)) (freshCaller (seeded F.cap (v.2 red)) F.cap.interior true))[i]?).bind
      (fun d => descendCaller (seeded F.cap (v.2 red)) d []) = some c'' from f1)
    obtain rfl : freshCaller (seeded F.cap (v.2 red)) F.cap.interior true = c' := Option.some.inj c1
    rw [g1, ← g2]; rfl
  · obtain ⟨c'', f1, f2⟩ := c10 [] (by simp) (by simp)
    obtain rfl : c'' = c' := Option.some.inj (f1.symm.trans c1)
    have f3 := f2.2.2.2.2.2.2.2.2.2 (by simp; omega)
    rw [hD, ← c5, ← c6, b3, b4] at f3
    exact P660.pathNear_mono (c9.trans a3) f3

/-- **The drawn main explorations beside the callers of the capped disks.** -/
theorem mate_eventually {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)} (S : Scene Φ q) (n : ℕ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ j in atTop, Mate Φ (q.2 S.red) (fun p => S.m (S.E S.red p)) n η ε (S.w j).2.main (splitAt (S.w j).2.trace (S.w j).2.target) (wordOf (S.w j).2.trace)
      (Coloured.interiorAt S.red (S.J j)).dart (S.h j) := by
  obtain ⟨-, -, v, hv, hT⟩ := S.run.frames
  obtain ⟨δ₁, hδ₁, hm₁⟩ := P660.uniform (f := S.m) (show 0 < ε / 8 by positivity)
  obtain ⟨δ₂, hδ₂, hm₂⟩ := P660.uniform (f := (S.E S.red).trans S.m) (show 0 < ε / 8 by positivity)
  obtain ⟨η', hη', hlt⟩ := exists_between (show 0 < min (min (δ₁ / 3) (δ₂ / 2)) (min (min η 1) (min (1 / ((n : ℝ) + 2)) (1 / (1 / η + 2)))) by positivity)
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hlt
  have a5' : (n : ℝ) + 2 < 1 / η' := by rw [lt_div_iff₀ hη']; rwa [lt_div_iff₀ (by positivity), mul_comm] at a5
  have a6' : 1 / η + 2 < 1 / η' := by rw [lt_div_iff₀ hη']; rwa [lt_div_iff₀ (by positivity), mul_comm] at a6
  have hpos : ∀ᶠ j in atTop, 0 < (codeDisk (v j).1 S.red).1 := by
    filter_upwards [(hv S.red).eventually (lt_mem_nhds S.run.pos)] with j h3
    by_contra h
    have : (codeDisk (v j).1 S.red).1 = 0 := by omega
    rw [this, Nat.cast_zero, zero_div] at h3
    exact lt_irrefl _ h3
  filter_upwards [hT η' hη', hpos, S.settles (ε / 8) (by positivity), (Metric.tendsto_nhds.1 S.small) (ε / 8) (by positivity)] with j h1 h2 h3 h4
  have hκ : S.κ j < ε / 8 := (le_abs_self _).trans_lt (by simpa using h4)
  exact mate_one (S.seen j) (S.chart j) h2 hη' h1 h3 hκ hm₁ hm₂ (by linarith) (by linarith) a3.le
    (by linarith [show 0 < 1 / η by positivity]) (by linarith)

end CriticalFK.P2064
