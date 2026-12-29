import CriticalFK.P100Rem
import CriticalFK.P100Kernel

/-! A disk with two marks and a translated strip: the automorphism, the scaled branch, and the transfer
of the goodness of all cuts from the strip to the disk. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open S04 (DiskAut autMap uncayley)
open P88 (moved)
open P106 (Gen)
open P110 (tra)

variable {γ : ℝ} {d d' : MarkedD} {g g' : Geometry}

/-- the strip field of a disk in its parent chart -/
def flat (γ : ℝ) (d : MarkedD) : S04.StripField := chg γ quantumStrip (fun u => pc d (Complex.exp u)) (unitField γ d.1.1)

theorem pc_conf (hd : P112.Marks d) : Conf (pc d) hWin dWin := by
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hb : BijOn (pc d) QuantumZipper.H IGBlueprint.D := P110.mo_bij hd.1 (P101.mid_norm _ _) hm
  refine ⟨fun z hz => (P110.mo_cont hm (le_of_lt (S03F1.mem_half.1 hz))).differentiableWithinAt, hb.injOn, fun z hz => ?_⟩
  rw [ball_eq]; exact hb.mapsTo hz

/-- **A disk with two marks and its translated strip.** -/
theorem cov_flat (γ : ℝ) (hd : P112.Marks d) (v : ℝ) : ∃ A : DiskAut,
    Cov γ A (Real.exp v ^ 2).toNNReal d (fieldParent (tra γ v (flat γ d))) := by
  have hx : ‖d.1.2‖ = 1 := hd.1
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hm1 := P101.mid_norm d.1.2 d.2
  have hv := Real.exp_pos v
  have hs : Real.sqrt ((Real.exp v ^ 2).toNNReal : ℝ) = Real.exp v := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hv.le]
  have key : ∀ w : ℂ, 0 ≤ w.im → autMap (P110.aut hx hm1 hm hv) (S04.cayley w) = pc d ((Real.exp v : ℂ) * w) := fun w hw => by
    have h1 : ‖S04.cayley w‖ ≤ 1 := by
      rw [← P106.cayley_mo hw]
      rcases hw.eq_or_lt with h | h
      · exact (P110.mo_real (by simp) Complex.norm_I (by simp) h.symm).le
      · exact (P110.mo_lt (by simp) Complex.norm_I (by simp) h).le
    rw [P110.aut_apply hx hm1 hm hv h1 (P101.cayley_ne_one _), P101.uncayley_cayley hw]; rfl
  refine ⟨P110.aut hx hm1 hm hv, hd, strip_marks _, fun w hw => ?_, ?_, ?_⟩
  · rw [show P101.mid (fieldParent (tra γ v (flat γ d))).1.2 (fieldParent (tra γ v (flat γ d))).2 = Complex.I from P106.mid_strip, hs]
    show autMap _ (P110.Mo (-1) Complex.I w) = _
    rw [P106.cayley_mo hw]; exact key w hw
  · show autMap _ 1 = d.2
    rw [P110.aut_one]; exact P101.mid_sq hd.1 hd.2.1
  · show chg γ dWin (fun z => Complex.log (uncayley z)) (tra γ v (flat γ d)) = _
    unfold tra flat
    have c1 : Conf (fun u => pc d (Complex.exp u)) quantumStrip dWin := (pc_conf hd).comp S06O2.conf_exp
    rw [chg_comp γ c1 (P110.conf_tra v), chg_comp γ (c1.comp (P110.conf_tra v)) conf_strip']
    refine S03S2.chg_congr' γ (fun z hz => ?_) _
    have hu : uncayley z ∈ QuantumZipper.H := P88.conf_uncayley.maps hz
    show pc d (Complex.exp (Complex.log (uncayley z) + (v : ℂ))) = _
    rw [Complex.exp_add, P106.exp_log hu, mul_comm, ← Complex.ofReal_exp, ← key _ (le_of_lt hu),
      P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hz))]

/-- a strip is its own flat field -/
theorem flat_strip (h : S04.StripField) : flat γ (fieldParent h) = h := by
  unfold flat
  show chg γ quantumStrip _ (chg γ dWin (fun z => Complex.log (uncayley z)) h) = _
  have c1 : Conf (fun u => pc (fieldParent h) (Complex.exp u)) quantumStrip dWin := (pc_conf (strip_marks h)).comp S06O2.conf_exp
  rw [chg_comp γ conf_strip' c1]
  refine (S03S2.chg_congr' γ (g := id) (fun u hu => ?_) _).trans (chg_id γ _)
  have hw : 0 < (Complex.exp u).im := P106.exp_mem hu
  show Complex.log (uncayley (pc (fieldParent h) (Complex.exp u))) = u
  unfold pc
  rw [show P101.mid (fieldParent h).1.2 (fieldParent h).2 = Complex.I from P106.mid_strip,
    show P110.Mo (fieldParent h).1.2 Complex.I (Complex.exp u) = S04.cayley (Complex.exp u) from P106.cayley_mo hw.le,
    P101.uncayley_cayley hw.le, P106.log_exp hu]

/-- The translated strip field is moved. -/
theorem moved_tra (γ v : ℝ) (h : S04.StripField) : ∃ A : DiskAut, ofStrip γ (tra γ v h) = moved γ A (ofStrip γ h) := by
  obtain ⟨A, k⟩ := cov_flat γ (strip_marks h) v
  rw [flat_strip] at k
  exact ⟨A, moved_unit γ (d := S04.diskState γ h) (d' := S04.diskState γ (tra γ v h)) A k.field⟩

/-- The two standard strip fields of a disk of a strip differ by a translation. -/
theorem flat_seen {H : S04.StripField} {x b : ℂ} (h : P110.Marks x b) :
    ∃ t : ℝ, flat γ ((S04.diskState γ H, x), b) = tra γ t (seenFrom γ ((S04.diskState γ H, x), b)) := by
  obtain ⟨t, ht⟩ := P110.raw_eq (γ := γ) h (S04.diskState γ H) 0
  refine ⟨t, ?_⟩
  rw [P110.raw_same (γ := γ) h.two (S04.diskState γ H) 0] at ht
  unfold seenFrom
  refine Eq.trans ?_ ht
  unfold flat P110.praw
  refine S03S2.chg_congr' γ (fun u hu => ?_) _
  show P110.Mo x (P101.mid x b) _ = P110.Mo x (P110.mid x b) _
  rw [P110.mid_same]

/-! ### All cuts are good -/

open P112 (Cht) in
/-- The goodness of the cuts passes to the first parent. -/
theorem good_back {A : DiskAut} {c : ℝ≥0} {B : Set HField} (hB : Nice γ B) (k : Cov γ A c d d') (s : Scaled c g g') (hf : Fair g)
    (hgood : AllGood γ B d' g') : AllGood γ B d g := by
  intro n x hx
  have hf' := s.fair hf
  obtain ⟨h1, h2, h3⟩ := raw_iff.1 hx
  set q := rationalPoint n
  set q0 := autMap (P88.autI A) q with hq0
  have eq0 : autMap A q0 = q := aut_right A (mem_D.1 h1.1).le
  have hD0 : q0 ∈ IGBlueprint.D := aut_ball _ h1.1
  have hc0 : Cuts d' g' q0 := (k.cuts s hf hD0).1 (by rw [eq0]; exact h1)
  set p' := rationalPoint (firstProbe (bornRegion d' g' q0))
  have hp' : p' ∈ bornRegion d' g' q0 := hc0.probe k.marks' hf'
  have hcp : Cuts d' g' p' := hc0.of_mem k.marks' hf' hp'
  have er : bornRegion d' g' p' = bornRegion d' g' q0 := hc0.region_eq k.marks' hf' hp'
  have hx' : rawCut γ d' g' _ = some (recd γ d' g' p') := hc0.raw k.marks' hf' γ
  have eU : autMap A '' bornRegion d' g' p' = bornRegion d g q := by rw [er, ← k.region s hf hD0, eq0]
  have cF := h1.chart k.marks hf
  have cF' := hcp.chart k.marks' hf'
  obtain ⟨θ, hθ⟩ := chart_aut A cF cF' hcp.sub eU
  have hu := child_unit (γ := γ) cF h1.sub cF' hcp.sub k.field hθ
  have e : ofStrip γ (recd γ d' g' p').disk.1.1 = moved γ θ (ofStrip γ (recd γ d g q).disk.1.1) := moved_unit γ θ hu
  rw [h3]
  have e4 : unitField γ (recd γ d g q).disk.1 = chg γ dWin (autMap (P88.autI θ)) (unitField γ (recd γ d' g' p').disk.1) := by
    show unitField γ (pulledDisk γ d.1.1 _) = chg γ dWin _ (unitField γ (pulledDisk γ d'.1.1 _))
    rw [hu, chg_comp γ (P88.conf_aut θ) (P88.conf_aut _)]
    refine ((S03S2.chg_congr' γ (g := id) (fun z hz => ?_) _).trans (chg_id γ _)).symm
    exact aut_right θ (P88.mem_disk.1 hz).le
  have e5 := moved_unit γ _ e4
  rw [e5]; exact hB.inv _ _ (hgood _ _ hx')

theorem Rel.mk' {A : DiskAut} {c : ℝ≥0} {B : Set HField} (hB : Nice γ B) {h : S04.StripField} (k : Cov γ A c d (fieldParent h))
    (s : Scaled c g g') (hg : Fine2 g) (hg' : Fine2 g') (hgood : AllGood γ B (fieldParent h) g') : Rel γ B A c d (fieldParent h) g g' :=
  ⟨k, s, hg, hg', ⟨h, rfl⟩, good_back hB k s hg.fair hgood⟩

/-- Invariant functions of a translated strip. -/
theorem ends_tra (h : Subcritical γ) {B : Set HField} (hB : Nice γ B) {f : S04.StripField} (hf : ofStrip γ f ∈ B) (v : ℝ)
    {V : Type} {F : MarkedD → V} (hF : MarkInvariant γ F) : F (ends γ f) = F (ends γ (tra γ v f)) := by
  obtain ⟨A, k⟩ := cov_flat γ (strip_marks f) v
  rw [flat_strip] at k
  have e1 : autMap A 1 = 1 := k.tgt
  have e2 : autMap A (-1) = -1 := by
    have h1 := k.chart 0 (by simp)
    have h0 : ∀ m : ℂ, m ≠ 0 → P110.Mo (-1) m 0 = -1 := fun m hm => by
      unfold P110.Mo; rw [mul_zero, zero_add, zero_add, mul_one, mul_div_assoc, div_self hm, mul_one]
    have hm : ∀ f : S04.StripField, P101.mid (fieldParent f).1.2 (fieldParent f).2 ≠ 0 := fun f => by
      rw [show P101.mid (fieldParent f).1.2 (fieldParent f).2 = Complex.I from P106.mid_strip]; exact Complex.I_ne_zero
    rw [mul_zero] at h1
    exact ((congrArg (autMap A) (h0 _ (hm _))).symm.trans h1).trans (h0 _ (hm _))
  exact mark_corr h hB hf (f' := tra γ v f) k.field (by simp) e2 (by simp) e1 hF

/-! ### The function of one disk and one branch -/

/-- a test of the observed cuts and of the remaining disk, on survival -/
def test (γ : ℝ) (t : ℝ≥0) (F : CutConfiguration → MarkedD → ℝ≥0∞) (d : MarkedD) (g : Geometry) : ℝ≥0∞ :=
  {p : MarkedD × Geometry | Survives (pinchRun γ p.1 p.2) t}.indicator
    (fun p => F (observedCuts (pinchRun γ p.1 p.2) t) (state γ p.1 p.2 (completeAt γ p.1 p.2 t))) (d, g)

/-- invariance of a test in both arguments -/
structure Inv2 (γ : ℝ) (F : CutConfiguration → MarkedD → ℝ≥0∞) : Prop where
  cuts : ∀ x C C', SameCutObservations γ C C' → F C x = F C' x
  mark : ∀ C, MarkInvariant γ (F C)

/-- **A test has the same value on corresponding disks.** -/
theorem test_same (h : Subcritical γ) {A : DiskAut} {c : ℝ≥0} {B : Set HField} (hB : Nice γ B) (r : Rel γ B A c d d' g g')
    {t : ℝ≥0} {F : CutConfiguration → MarkedD → ℝ≥0∞} (hF : Inv2 γ F)
    (hr : Survives (pinchRun γ d' g') t → ofStrip γ (rest γ d' g' (completeAt γ d' g' t)) ∈ B) :
    test γ t F d g = test γ t F d' g' := by
  unfold test
  by_cases hs : Survives (pinchRun γ d' g') t
  · have hs' := (r.survives h hB t).2 hs
    rw [indicator_of_mem (show (d, g) ∈ {p : MarkedD × Geometry | Survives (pinchRun γ p.1 p.2) t} from hs'),
      indicator_of_mem (show (d', g') ∈ {p : MarkedD × Geometry | Survives (pinchRun γ p.1 p.2) t} from hs)]
    dsimp only
    rw [hF.cuts _ _ _ (r.cuts h hB t)]
    have hr' := hr hs
    have e := rest_cov r.cov r.scl r.fin.gen r.fin'.gen (completeAt γ d' g' t)
    rw [← r.complete h hB t] at e
    obtain ⟨θ, hθ⟩ := moved_tra γ (Real.log (Real.sqrt c)) (rest γ d g (completeAt γ d g t))
    have hr2 : ofStrip γ (rest γ d g (completeAt γ d g t)) ∈ B := by
      obtain ⟨θ', hθ'⟩ := moved_tra γ (-Real.log (Real.sqrt c)) (rest γ d' g' (completeAt γ d' g' t))
      rw [e, P110.tra_tra, neg_add_cancel, P110.tra_zero] at hθ'
      rw [hθ', ← e]; exact hB.inv _ _ hr'
    rw [state_rest h hB r.cov.marks r.fin.gen _ hr2 (hF.mark _), state_rest h hB r.cov.marks' r.fin'.gen _ hr' (hF.mark _), e]
    exact ends_tra h hB hr2 _ (hF.mark _)
  · have hs' := mt (r.survives h hB t).1 hs
    rw [indicator_of_notMem (show (d, g) ∉ {p : MarkedD × Geometry | Survives (pinchRun γ p.1 p.2) t} from hs'),
      indicator_of_notMem (show (d', g') ∉ {p : MarkedD × Geometry | Survives (pinchRun γ p.1 p.2) t} from hs)]

end CriticalFK.P100
#print axioms CriticalFK.P100.test_same
