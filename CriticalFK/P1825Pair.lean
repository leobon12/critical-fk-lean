import CriticalFK.P1825Step
import CriticalFK.P1825Aim

/-! P1825: a caller c below the entry d and a caller q below a question to the disk of d, both in the same disk. Their targets are in
one window, so their nodes agree up to the time θ before the end. -/
noncomputable section
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 S03 S08 P656 P659
open P1558 (Twin same_boundary)
open P1291 (Ready)
open P1294 (nodeLabels nodeLife nodePath)
open P1295 (nodePerim)
open P559 (nodeArea)

variable {k : ℕ} {x : FiniteSample k}

/-- The same disk, both from slot 0; c has the labels of d, q has the labels of the pool of the disk of d. -/
structure Twinned (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (w : Plan)
    (c q : FanCaller (ST1.representative x.1.1)) : Prop where
  disks : DiskRel Eq c.disk q.disk
  blue : q.disk.blue = c.disk.blue
  good : P1589.Good x c
  good' : P1589.Good x q
  zero : c.sourceIndex = 0
  zero' : q.sourceIndex = 0
  lab : ∀ j, c.targetAt x j = d.targetAt x j
  lab' : ∀ j, q.targetAt x j = poolSlot x d.disk j
  elig : ∀ t, t ∈ c.eligible ↔ t ∈ d.eligible ∧ t ∈ c.disk.boundary
  elig' : ∀ t, t ∈ q.eligible ↔ t ∈ (mapAsked x d.disk w).eligible ∧ t ∈ c.disk.boundary
  rim : P964.Rimmed (x := x) d.disk.boundary c.disk
  arc : Arc d.disk.boundary c.disk.boundary

/-- `Clear.apart` at one caller. -/
def Tidy (x : FiniteSample k) (ε : ℝ) (N : ℕ) (d c : FanCaller (ST1.representative x.1.1)) : Prop :=
  ∀ m < N, ∀ t ∈ d.disk.boundary, d.targetAt x m = some t → ∀ s ∈ d.disk.boundary, Close x ε d.disk s t →
    s ≠ c.active ∧ (s ∈ c.disk.boundary ↔ t ∈ c.disk.boundary)

theorem target_first {c : FanCaller (ST1.representative x.1.1)} {n t : ℕ} (h : c.targetAt x n = some t) (h1 : t ∈ c.eligible)
    (h2 : t ≠ c.active) (h3 : ∀ m < n, ∀ u, c.targetAt x m = some u → u ∉ c.eligible) : c.target x = some t := by
  have he : ∃ j, ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := ⟨n, t, h, h1, h2⟩
  have hn : Nat.find he = n := by
    refine (Nat.find_eq_iff he).2 ⟨⟨t, h, h1, h2⟩, ?_⟩
    rintro m hm ⟨u, h4, h5, -⟩
    exact h3 m hm u h4 h5
  unfold FanCaller.target
  rw [dite_eq_left he, hn, h]

section
variable {d c q : FanCaller (ST1.representative x.1.1)} {P κ θ ε : ℝ} {K N : ℕ} {w : Plan}

/-- The first label of d on the disk of c, its window, and the first label of the pool in one of the windows. -/
theorem aim (A : Aimed x d ε N w) (hK : w.length = K) (T : Tidy x ε N d c) (hF : Firm x P κ θ K d c)
    (h1 : ∀ t ∈ c.eligible, t ∈ d.disk.boundary) (h2 : ∀ t ∈ c.eligible, t ∈ c.disk.boundary) :
    ∃ s ∈ w, ∃ t t', d.targetAt x s.2.1 = some t ∧ t ∈ c.eligible ∧ t ≠ c.active ∧
      (∀ m < s.2.1, ∀ u, d.targetAt x m = some u → u ∉ c.disk.boundary) ∧
      poolSlot x d.disk s.2.2 = some t' ∧ t' ∈ (mapAsked x d.disk w).eligible ∧ t' ∈ c.disk.boundary ∧ t' ≠ c.active ∧
      (∀ j < s.2.2, ∀ u, poolSlot x d.disk j = some u → u ∈ (mapAsked x d.disk w).eligible → u ∉ c.disk.boundary) ∧
      Close x ε d.disk t' t ∧ t' ∈ d.disk.boundary := by
  obtain ⟨n, t, ht, hte, hfirst, hcard⟩ := hF.first
  have htD := h1 t hte
  have htc := h2 t hte
  obtain ⟨s, hs, rfl⟩ := A.mem n t ht htD (hK ▸ hcard)
  obtain ⟨hN, t0, t', e0, -, hp, ht'D, hin, hclose⟩ := A.spot s hs
  obtain rfl : t0 = t := Option.some.inj (e0.symm.trans ht)
  have hself : Close x ε d.disk t0 t0 := by
    have := hclose t' hin
    unfold Close at this ⊢
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans this
  obtain ⟨a1, -⟩ := T _ hN t0 htD ht t0 htD hself
  obtain ⟨b1, b2⟩ := T _ hN t0 htD ht t' ht'D (hclose t' hin)
  refine ⟨s, hs, t0, t', ht, hte, a1, hfirst, hp, (A.elig t').2 ⟨ht'D, s, hs, hin⟩, b2.2 htc, b1, ?_, hclose t' hin, ht'D⟩
  intro j hj u hu hue huc
  obtain ⟨huD, s', hs', hin'⟩ := (A.elig u).1 hue
  obtain ⟨hN', t1, -, e1, ht1D, -, -, -, hclose'⟩ := A.spot s' hs'
  have h3 : t1 ∈ c.disk.boundary := (T _ hN' t1 ht1D e1 u huD (hclose' u hin')).2.1 huc
  have h4 : ¬ s'.2.1 < s.2.1 := fun h => hfirst _ h t1 e1 h3
  rcases Nat.lt_or_ge s.2.1 s'.2.1 with h | h
  · have := (A.hit s hs s' hs').1 h
    exact A.first s' hs' j (by omega) u hu hin'
  · obtain rfl := (A.hit s hs s' hs').2 (by omega)
    exact A.first s hs j hj u hu hin'

theorem Twinned.active (H : Twinned x d w c q) : q.active = c.active := by
  unfold FanCaller.active
  rw [H.zero, H.zero', same_boundary H.disks]

/-- Both callers have targets, close to each other. -/
theorem Twinned.ready (H : Twinned x d w c q) (hv : CallerValid d) (A : Aimed x d ε N w) (hK : w.length = K) (T : Tidy x ε N d c)
    (hF : Firm x P κ θ K d c) (hs : ε * d.disk.filling.1 ≤ θ * κ * P) :
    ∃ t t', Ready x c t ∧ Ready x q t' ∧ t' ∈ c.disk.boundary ∧
      |(c.disk.boundary.idxOf t' : ℝ) - c.disk.boundary.idxOf t| ≤ θ * κ * P := by
  have hE : ∀ t ∈ c.eligible, t ∈ d.disk.boundary := fun t ht => hv.2.1 t ((H.elig t).1 ht).1
  obtain ⟨s, -, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := aim A hK T hF hE H.good.1.2.1
  have hc : c.target x = some t := target_first ((H.lab _).trans h1) h2 h3 fun m hm u hu hue =>
    h4 m hm u ((H.lab m).symm.trans hu) (H.good.1.2.1 u hue)
  have hq : q.target x = some t' := target_first ((H.lab' _).trans h5) ((H.elig' t').2 ⟨h6, h7⟩) (H.active ▸ h8)
    fun m hm u hu hue => h9 m hm u ((H.lab' m).symm.trans hu) ((H.elig' u).1 hue).1 ((H.elig' u).1 hue).2
  refine ⟨t, t', ⟨H.good.1, H.good.2, H.zero, hc⟩, ⟨H.good'.1, H.good'.2, H.zero', hq⟩, h7, ?_⟩
  rw [arc_dist H.arc (boundary_nodup _ hv.1) h11 (hE t h2) h7 (H.good.1.2.1 t h2)]
  exact h10.trans hs

/-- As long as the sides of c are long, the second target is on a long side. -/
theorem Twinned.height (hκ : 0 < κ * P) (hθ : θ ≤ 1 / 2) (hF : Firm x P κ θ K d c) {t t' : ℕ} (hc : Ready x c t)
    (hq : Ready x q t') (hD : DiskRel Eq c.disk q.disk)
    (near : |(c.disk.boundary.idxOf t' : ℝ) - c.disk.boundary.idxOf t| ≤ θ * κ * P) {n : ℕ} (hn : n ≤ (callerTrace x c).length)
    (hl : ∀ m < n, (m : ℝ) + θ * F05.peelingTime P ≤ (callerTrace x c).length) :
    c.disk.boundary.idxOf t' ≠ c.disk.boundary.idxOf t → ∀ m ≤ n,
      P1291.heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf t') <
        (P661.callerSides x c m).get (P1291.sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf t')) := by
  have hB := same_boundary hD
  have h0 := hq.index_pos
  have h1 := hq.index_lt
  rw [← boundary_length, ← hB] at h1
  rw [← hB] at h0
  rw [boundary_length] at h1
  intro hne
  exact height_low hc h0 h1 (near.trans (by nlinarith)) (fun m hm e he => hF.held m e he (hl m hm)) hn hne

theorem perim_ready {t : ℕ} (hc : Ready x c t) (P unit : ℝ) (m : ℕ) :
    nodePerim (.inr (callerNode x c m P unit)) = ((c.disk.filling.1 : ℝ) - 2) / P := by
  show callerPath x c P 0 0 + callerPath x c P 0 1 = _
  rw [P1557.path_zero, hc.split]
  have h0 := hc.index_pos
  have h1 := hc.index_lt
  generalize c.disk.boundary.idxOf t = i at *
  change ((i - 1 : ℕ) : ℝ) / P + ((c.disk.filling.1 - i - 1 : ℕ) : ℝ) / P = _
  rw [← add_div, ← Nat.cast_add, show i - 1 + (c.disk.filling.1 - i - 1) = c.disk.filling.1 - 2 by omega, Nat.cast_sub (by omega)]
  norm_num

/-- **The two nodes agree.** -/
theorem Twinned.soft (H : Twinned x d w c q) (hv : CallerValid d) (A : Aimed x d ε N w) (hK : w.length = K) (T : Tidy x ε N d c)
    (hF : Firm x P κ θ K d c) (hs : ε * d.disk.filling.1 ≤ θ * κ * P) (hP : 1 < P) (hκ : 0 < κ) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2)
    (hf : q.fresh = false) (hp : c.positive = false) (hp' : q.positive = false) (m m' : ℕ) (unit : ℝ) :
    Soft θ w (callerNode x c m P unit) (callerNode x q m' P unit) ∧ κ ≤ nodePerim (.inr (callerNode x q m' P unit)) := by
  have hP0 : 0 < P := by linarith
  have hτ := P163.clock_pos hP
  obtain ⟨t, t', hc, hq, htc, near⟩ := H.ready hv A hK T hF hs
  have hB := same_boundary H.disks
  have hper : q.disk.filling.1 = c.disk.filling.1 := (congrArg Sigma.fst H.disks.choose).symm
  have hsize : κ * P ≤ (c.disk.filling.1 : ℝ) - 2 := by linarith [hF.size]
  have hbig : (0 : ℝ) < c.disk.filling.1 := by nlinarith
  have hcf := hF.old
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show (c.positive, callerDirection x c) = (q.positive, callerDirection x q)
    simp [callerDirection, hp, hp']
  · show (if c.fresh ∧ 0 < c.disk.filling.1 then _ else (0 : ℝ)) = 0
    simp [hcf]
  · show (if q.fresh ∧ 0 < q.disk.filling.1 then _ else (0 : ℝ)) = 0
    simp [hf]
  · exact congrArg (fun F : Filling => ENNReal.ofReal (unit * (S03.diskVolume F.2 : ℝ))) H.disks.choose
  · rw [perim_ready hc, perim_ready hq, hper]
  · intro s hs
    change (s : ℝ≥0∞) + ENNReal.ofReal θ < ENNReal.ofReal ((callerTrace x c).length / F05.peelingTime P) at hs
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add s.coe_nonneg hθ.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
      lt_div_iff₀ hτ] at hs
    have h0 : 0 ≤ (s : ℝ) * F05.peelingTime P := by positivity
    have h1 : 0 < θ * F05.peelingTime P := by positivity
    have h2 := Nat.floor_le h0
    have h3 : ⌊(s : ℝ) * F05.peelingTime P⌋₊ < (callerTrace x c).length := by
      have : ((⌊(s : ℝ) * F05.peelingTime P⌋₊ : ℕ) : ℝ) < (callerTrace x c).length := by linarith
      exact_mod_cast this
    refine agree_route hc hq H.disks (N := ⌊(s : ℝ) * F05.peelingTime P⌋₊ + 1) h3
      (Twinned.height (by positivity) hθ' hF hc hq H.disks near h3 fun m hm => ?_) hP (by exact_mod_cast (Nat.lt_floor_add_one _).le)
    have : (m : ℝ) ≤ (⌊(s : ℝ) * F05.peelingTime P⌋₊ : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 hm
    linarith
  · intro s hsw
    obtain ⟨hN, u, u', e, huD, e', hu'D, hin, hclose⟩ := A.spot s hsw
    refine ⟨(c.disk.boundary.idxOf u : ℝ) / c.disk.filling.1, (c.disk.boundary.idxOf u' : ℝ) / c.disk.filling.1, ?_, ?_, ?_⟩
    · rw [labels_place, H.lab, e]; rfl
    · rw [labels_place, H.lab', e', ← hB, hper]; rfl
    · have hiff := (T _ hN u huD e u' hu'D (hclose u' hin)).2
      have hc0 := hclose u' hin
      rw [← sub_div, abs_div, abs_of_pos hbig, div_le_iff₀ hbig]
      by_cases hu : u ∈ c.disk.boundary
      · rw [abs_sub_comm, arc_dist H.arc (boundary_nodup _ hv.1) hu'D huD (hiff.2 hu) hu]
        refine (hc0.trans hs).trans ?_
        nlinarith
      · rw [List.idxOf_of_notMem hu, List.idxOf_of_notMem fun h => hu (hiff.1 h), sub_self, abs_zero]
        positivity
  · rw [perim_ready hq, hper, le_div_iff₀ hP0]
    exact hsize
end
end CriticalFK.P1825
