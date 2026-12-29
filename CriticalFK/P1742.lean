import CriticalFK.P1742Trunks

/-! P1742: `P1257.CarriesAll`, with the constant 320 and without hypotheses. The trunk of the joined sphere
and the trunk of the original one are drawn from one code (`P1742Trunks`); the tips are compared by
`P1742.blue_le` and `P1742.red_le`; the clause on separators is read off `P1740`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open I01 S19 P490 P1285 P1257

section
variable {q : ℕ} {D : S03.Disk q} {red : Bool} {J : JoinedDisk q D}

/-! ### Separators -/

/-- The corner read at a point of a separator is near one vertex of the separator. -/
theorem sep_near (ell : ℝ) (h : Coloured.ExactAt red J) (coins : ℕ → Bool) {j : ℕ} {t : ℝ}
    (hv : ValidSeparator (Coloured.geometryOf J red ell coins) (separatorCandidate J.sample j))
    (hz : (Coloured.geometryOf J red ell coins).trajectory t ∈ (separatorCandidate J.sample j).realTrace) :
    ∃ w ∈ (separatorCandidate J.sample j).vertices, (Coloured.geometryOf J red ell coins).distance
      ((Coloured.geometryOf J red ell coins).blue t) w ≤ max 1 ell := by
  obtain ⟨a, ha, b, hb, hab, hx, hK⟩ := P1740.trace_step ell hv hz
  obtain ⟨w, hw, hw', d, hd, ho, hs⟩ := Red.step_half J hab hx
  have hwl : w ∈ (separatorCandidate J.sample j).vertices := by
    rcases hw with rfl | rfl <;> assumption
  refine ⟨w, hwl, ?_⟩
  cases red with
  | false => exact (P1740.blue_tip J.sample hd ho).trans (le_max_left _ _)
  | true =>
    have hcap := P1740.cap_outside ell h coins
    exact P1740.red_tip ell h hd hw' ho fun he => hcap (he ▸ Red.half_start J d ▸ hK (hs ⟨0, rfl⟩))

theorem sep_path (ell : ℝ) (h : Coloured.ExactAt red J) (coins : ℕ → Bool) {j : ℕ}
    (hv : ValidSeparator (Coloured.geometryOf J red ell coins) (separatorCandidate J.sample j)) :
    ∀ u ∈ (separatorCandidate J.sample j).vertices, ∀ w ∈ (separatorCandidate J.sample j).vertices,
      (Coloured.geometryOf J red ell coins).distance u w ≤ separatorCost (separatorCandidate J.sample j) := by
  cases red with
  | false =>
    exact P1740.path_bound (siteDistance_self J.sample) (P1740.siteDistance_comm J.sample)
      (P1740.siteDistance_triangle J.sample) _ (P1740.real_chain ell hv) (fun _ _ h => P1740.site_step J h.1)
  | true =>
    exact P1740.path_bound (redDistance_self J ell) (redDistance_comm J ell)
      (redDistance_triangle J ell) _ (P1740.real_chain ell hv)
      (fun _ _ h' => P1740.red_step ell (P1740.cap_outside ell h coins) h'.1 h'.2)

/-! ### The trunk of the joined sphere is an original trunk -/

abbrev code (red : Bool) (J : JoinedDisk q D) (coins : ℕ → Bool) : EmbeddedCode (mp J) :=
  (diskCode D coins, Coloured.interiorAt red J)

theorem perimeter (coins : ℕ → Bool) : (diskCode D coins).perimeter = q :=
  P503.represents_perimeter (P503.DiskEncoding_of.1 q D coins).2.1

theorem good (h : Coloured.ExactAt red J) (coins : ℕ → Bool) : P1253.Good (code red J coins) :=
  ⟨(P503.DiskEncoding_of.1 q D coins).1, (P503.DiskEncoding_of.1 q D coins).2.1, geo h⟩

theorem point_eq (coins : ℕ → Bool) (t : ℝ) :
    Coloured.pointAt red J coins t = at_ J.sample (code red J coins) t := by
  have hB : (F14.segmentBudget (diskCode D coins).perimeter : ℝ) ≠ 0 := by
    have : 0 < F14.segmentBudget (diskCode D coins).perimeter :=
      lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    exact_mod_cast this.ne'
  unfold at_ originalTrunkPoint
  simp only [mul_div_cancel₀ _ hB]
  simp only [perimeter]
  rfl

theorem curve_eq (h : Coloured.ExactAt red J) (hq : 0 < q) (coins : ℕ → Bool) (t : ℝ) :
    Coloured.curveAt red J coins t = at_ J.sample (code red J coins) t := by
  have hc : Continuous (Coloured.pointAt red J coins) := by
    have := (trunk_at J.sample (code red J coins) (good h coins) ((perimeter coins).symm ▸ hq)).2.2.1
    rw [funext (point_eq (red := red) (J := J) coins)]
    exact this.comp (continuous_id.div_const _)
  unfold Coloured.curveAt
  rw [dite_eq_left hc]
  exact point_eq coins t

/-! ### The distance of the drawing, on flags -/

/-- The distance of the drawing between the corners which are read in two flags. -/
def dist (red : Bool) (ell : ℝ) (J : JoinedDisk q D) (t u : ST1.Flag (ST4.size J.index)) : ℝ :=
  bif red then cdist ell J (redOf J t) (redOf J u) else dartDist (mp J) t.1 u.1

theorem distance_eq (h : Coloured.ExactAt red J) (hq : 0 < q) (ell : ℝ) (coins : ℕ → Bool) (r r' : ℝ) :
    (Coloured.geometryOf J red ell coins).distance ((Coloured.geometryOf J red ell coins).blue r)
      ((Coloured.geometryOf J red ell coins).blue r') =
    dist red ell J (P1740.tipFlag J.sample (at_ J.sample (code red J coins) r))
      (P1740.tipFlag J.sample (at_ J.sample (code red J coins) r')) := by
  rw [← curve_eq h hq, ← curve_eq h hq]
  cases red with
  | false => exact siteDistance_flags _ _
  | true =>
    have hc : ∀ x, Coloured.cornerOf J.sample (Coloured.redRepresentative J.sample x) =
        redOf J (P1740.tipFlag J.sample x) := by
      intro x; unfold Coloured.cornerOf Coloured.redRepresentative
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; rfl
    change Coloured.chainDist _ (Coloured.cornerOf _ (Coloured.redRepresentative _ _))
      (Coloured.cornerOf _ (Coloured.redRepresentative _ _)) = _
    rw [hc, hc]; rfl

variable {n : ℕ} {s : ST1.Sample (ST4.size n)} {v : S03.DiskDart D → S03.TutteSide (ST1.representative s.1)}
  {σ : ST1.Flag (ST4.size n)}

abbrev orig (red : Bool) (coins : ℕ → Bool) (v : S03.DiskDart D → S03.TutteSide (ST1.representative s.1))
    (σ : ST1.Flag (ST4.size n)) : EmbeddedCode (ST1.representative s.1) :=
  (diskCode D coins, ⟨⟨q, D⟩, v, σ, !red⟩)

theorem metric_orig {K : ℕ}
    (hK : ∀ a, incidenceDegree (ST1.faceRotation (ST1.representative s.1).1.val) a ≤ K) (A) :
    Metric s A (fun t u => dartDist (ST1.representative s.1) t.1 u.1) (K + 2) :=
  ⟨by positivity, fun _ _ => dartDist_comm _ _ _, fun _ _ _ => dartDist_tri _ _ _ _,
    fun _ _ _ _ hz _ => flag_near _ hz fun _ => hK _⟩

theorem metric_disk (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨q, D⟩, v, σ, !red⟩ : EmbeddedDisk (ST1.representative s.1))) {K : ℕ}
    (hK : ∀ a, incidenceDegree (ST1.faceRotation (ST1.representative s.1).1.val) a ≤ K) {ell : ℝ}
    (hell : 4 * K + 10 ≤ ell) :
    Metric J.sample (Coloured.interiorAt red J).cell (dist red ell J) (2 * ell) := by
  have k0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hm : max 1 ell = ell := max_eq_right (by linarith)
  cases red with
  | false =>
    exact ⟨by linarith, fun _ _ => dartDist_comm _ _ _, fun _ _ _ => dartDist_tri _ _ _ _,
      fun _ _ _ _ hz hc => (blue_near h g hK hz hc).trans (by linarith)⟩
  | true =>
    exact ⟨by linarith, fun _ _ => cdist_comm _ _ _, fun _ _ _ => cdist_tri _ _ _ _,
      fun _ _ _ _ hz hc => (red_near ell h hz hc).trans (by rw [hm])⟩

/-- **The tips.** -/
theorem tips (h : Coloured.ExactAt red J) (coins : ℕ → Bool) (hq : 0 < q)
    (hg : P1253.Good (orig red coins v σ)) {K : ℕ}
    (hK : ∀ a, incidenceDegree (ST1.faceRotation (ST1.representative s.1).1.val) a ≤ K) {ell : ℝ}
    (hell : 4 * K + 10 ≤ ell) (i j : ℕ) :
    ∃ t u t' u', On s t (tipAt s (orig red coins v σ) i) ∧ On s u (tipAt s (orig red coins v σ) j) ∧
      On J.sample t' (tipAt J.sample (code red J coins) i) ∧
      On J.sample u' (tipAt J.sample (code red J coins) j) ∧
      dartDist (ST1.representative s.1) t.1 u.1 ≤ dist red ell J t' u' := by
  have g := hg.geo
  have hgJ := good h coins
  have h0 : Same (G := ⟨q, D⟩) (inn J) v (Coloured.interiorAt red J) (orig red coins v σ).2 :=
    same_pos (geo h) ⟨⟨q, D⟩, id, _, σ, !red, rfl, rfl⟩ hq
  have hst := segment_same (diskCode D coins).perimeter (F14.segmentBudget (diskCode D coins).perimeter)
    _ _ _ hgJ hg h0
  have tip : ∀ i : ℕ, ∃ a, ((states (code red J coins))[i]?.getD (code red J coins).2).tip =
        sideOrigin (mp J) (inn J a) ∧
      ((states (orig red coins v σ))[i]?.getD (orig red coins v σ).2).tip =
        sideOrigin (ST1.representative s.1) (v a) ∧ P70.sideColor (mp J) (inn J a) = !red := by
    intro i
    obtain ⟨-, a, h1, h2, h3⟩ := getD_same hst h0 i
    refine ⟨a, h1, h2, h3.trans ?_⟩
    rcases hx : (states (code red J coins))[i]? with _ | T
    · change ((states (code red J coins))[i]?.getD _).blue = _
      rw [hx]; rfl
    · change ((states (code red J coins))[i]?.getD _).blue = _
      rw [hx]
      exact segment_blue _ _ _ _ T (List.mem_of_getElem? hx)
  obtain ⟨a, a1, a2, a3⟩ := tip i
  obtain ⟨b, b1, b2, b3⟩ := tip j
  unfold tipAt
  rw [a1, a2, b1, b2]
  cases red with
  | false =>
    have tw : ∀ a, P70.sideColor (mp J) (inn J a) = true → ∃ d e, Twin J v d e ∧
        sideOrigin (mp J) (inn J a) = Coloured.bluePoint (mp J) d ∧
        sideOrigin (ST1.representative s.1) (v a) = Coloured.bluePoint _ e := by
      intro a ha
      obtain ⟨d, hd⟩ := blue_corner _ ha
      obtain ⟨e, he⟩ := blue_corner _ ((color_eq h g a).symm.trans ha)
      exact ⟨d, e, ⟨a, hd, he⟩, hd, he⟩
    obtain ⟨d, e, t1, t2, t3⟩ := tw a a3
    obtain ⟨d', e', u1, u2, u3⟩ := tw b b3
    rw [t2, t3, u2, u3]
    exact ⟨(e, false), (e', false), (d, false), (d', false), ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
      blue_le h g t1 u1⟩
  | true =>
    obtain ⟨t, ht⟩ := red_corner _ a3
    obtain ⟨u, hu⟩ := red_corner _ b3
    have := red_le h g hK hq hell a b ht hu
    obtain ⟨c, w, hw⟩ := dartAt_spec (N := ST1.representative s.1) (sideOrigin _ (v a))
    obtain ⟨c', w', hw'⟩ := dartAt_spec (N := ST1.representative s.1) (sideOrigin _ (v b))
    exact ⟨(_, c), (_, c'), t, u, ⟨w, congrArg _ hw⟩, ⟨w', congrArg _ hw'⟩, ⟨_, congrArg _ ht.symm⟩,
      ⟨_, congrArg _ hu.symm⟩, this⟩

/-! ### One disk -/

theorem carry (red : Bool) (coins : ℕ → Bool) (hq : 0 < q) (hg : P1253.Good (orig red coins v σ)) {L : ℝ}
    (hL : 1 ≤ L) (hdeg : DegreeBound s.1 L) :
    let g := Coloured.drawing red (14 * L) q (D, coins)
    Joins g (320 * L) ∧ ∀ u ∈ Icc 0 (originalTrunk s (orig red coins v σ)).lifetime,
      ∀ w ∈ Icc 0 (originalTrunk s (orig red coins v σ)).lifetime,
        F14.segmentBudget q * u ∈ Icc 0 g.lifetime ∧ F14.segmentBudget q * w ∈ Icc 0 g.lifetime ∧
        primalDistance s (site s (orig red coins v σ) u) (site s (orig red coins v σ) w) ≤
          g.distance (g.blue (F14.segmentBudget q * u)) (g.blue (F14.segmentBudget q * w)) + 320 * L := by
  obtain ⟨J, hJ, h⟩ := P506.JoinedDiskRealization_of red q hq D
  have hdraw : Coloured.drawing red (14 * L) q (D, coins) = Coloured.geometryOf J red (14 * L) coins := by
    unfold Coloured.drawing; rw [hJ]
  rw [hdraw]
  have L0 : 0 ≤ L := by linarith
  have hK : ∀ a, incidenceDegree (ST1.faceRotation (ST1.representative s.1).1.val) a ≤ ⌊L⌋₊ :=
    fun a => Nat.le_floor (hdeg a).2
  have hKL : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le L0
  have hell : 4 * (⌊L⌋₊ : ℝ) + 10 ≤ 14 * L := by linarith
  have hm : max 1 (14 * L) = 14 * L := max_eq_right (by linarith)
  have mJ := metric_disk h hg.geo hK hell
  have mN := metric_orig (s := s) hK (orig red coins v σ).2.cell
  have hgJ := good h coins
  have hpJ : 0 < (code red J coins).1.perimeter := (perimeter coins).symm ▸ hq
  have hpN : 0 < (orig red coins v σ).1.perimeter := (perimeter coins).symm ▸ hq
  have tri : ∀ u v w, (Coloured.geometryOf J red (14 * L) coins).distance u w ≤
      (Coloured.geometryOf J red (14 * L) coins).distance u v +
        (Coloured.geometryOf J red (14 * L) coins).distance v w := by
    cases red with
    | false => exact P1740.siteDistance_triangle J.sample
    | true => exact redDistance_triangle J _
  have symm : ∀ u v, (Coloured.geometryOf J red (14 * L) coins).distance u v =
      (Coloured.geometryOf J red (14 * L) coins).distance v u := by
    cases red with
    | false => exact P1740.siteDistance_comm J.sample
    | true => exact redDistance_comm J _
  refine ⟨⟨tri, symm, ?_, ?_, ?_⟩, ?_⟩
  · cases red with
    | false => exact siteDistance_self J.sample
    | true => exact redDistance_self J _
  · intro r hr r' hr' hrr
    rw [distance_eq h hq]
    have := unit_near hgJ hpJ mJ hr hr' hrr
    linarith
  · intro j u w hv hu hw
    obtain ⟨a, ha, h1⟩ := sep_near _ h coins hv hu
    obtain ⟨b, hb, h2⟩ := sep_near _ h coins hv hw
    have h3 := sep_path _ h coins hv a ha b hb
    have h4 := tri ((Coloured.geometryOf J red (14 * L) coins).blue u) a
      ((Coloured.geometryOf J red (14 * L) coins).blue w)
    have h5 := tri a b ((Coloured.geometryOf J red (14 * L) coins).blue w)
    rw [symm b] at h5
    rw [hm] at h1 h2
    change _ ≤ separatorCost (separatorCandidate J.sample j) + _
    linarith
  · intro u hu w hw
    have hB : (0:ℝ) < F14.segmentBudget q := by
      have : 0 < F14.segmentBudget q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      exact_mod_cast this
    have life : (originalTrunk s (orig red coins v σ)).lifetime =
        (balancedSegment (diskCode D coins)).word.length / (F14.segmentBudget q : ℝ) := by
      change _ / (F14.segmentBudget (diskCode D coins).perimeter : ℝ) = _
      rw [perimeter]
    have inside : ∀ u ∈ Icc 0 (originalTrunk s (orig red coins v σ)).lifetime,
        F14.segmentBudget q * u ∈ Icc (0:ℝ) (balancedSegment (diskCode D coins)).word.length := by
      intro u hu
      rw [life, mem_Icc, le_div_iff₀ hB] at hu
      exact ⟨mul_nonneg hB.le hu.1, by rw [mul_comm]; exact hu.2⟩
    have curve : ∀ u, (originalTrunk s (orig red coins v σ)).curve u =
        at_ s (orig red coins v σ) (F14.segmentBudget q * u) := by
      intro u
      have hc := (trunk_at s (orig red coins v σ) hg hpN).2.2.1
      have : (originalTrunk s (orig red coins v σ)).curve = ⟨_, hc⟩ := dite_eq_left hc
      rw [this]
      change originalTrunkPoint s _ u = originalTrunkPoint s _ _
      congr 1
      change u = _ / (F14.segmentBudget (diskCode D coins).perimeter : ℝ)
      rw [perimeter, mul_div_cancel_left₀ _ hB.ne']
    refine ⟨inside u hu, inside w hw, ?_⟩
    rw [distance_eq h hq]
    have := compare hg hgJ hpN rfl mN mJ (tips h coins hq hg hK hell) (inside u hu) (inside w hw)
    have e : primalDistance s (site s (orig red coins v σ) u) (site s (orig red coins v σ) w) =
        dartDist (ST1.representative s.1)
          (P1740.tipFlag s (at_ s (orig red coins v σ) (F14.segmentBudget q * u))).1
          (P1740.tipFlag s (at_ s (orig red coins v σ) (F14.segmentBudget q * w))).1 := by
      rw [← siteDistance_flags, ← curve, ← curve]; rfl
    rw [e]
    linarith
end

/-- **The joined spheres carry the original sphere**, for both colours. -/
theorem CarriesAll_of : CriticalFK.P1257.CarriesAll := by
  refine ⟨320, by norm_num, ?_⟩
  rintro n s ⟨c, F, v, σ, b⟩ q ⟨D, coins⟩ L hg hp hy hL hd
  dsimp only at hy
  subst hy
  obtain rfl : F = ⟨q, D⟩ := P503.represents_unique _ hg.rep (P503.DiskEncoding_of.1 q D coins).2.1
  have hq : 0 < q := by
    have : 0 < (diskCode D coins).perimeter := hp
    rwa [perimeter] at this
  cases b with
  | false => exact carry true coins hq hg hL hd
  | true => exact carry false coins hq hg hL hd

end CriticalFK.P1742
#print axioms CriticalFK.P1742.CarriesAll_of
