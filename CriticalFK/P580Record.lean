import CriticalFK.P580Late

/-! P580: the regular buffered record of a late base with a helper next to its target (pp. 185--187). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P580
open I01 F14 S19 P587 S20

section Record
variable {z : FiniteBalancedSample} {e : PassageCase} {D : ℚ} {j : ℕ} {r P M : ℝ} {w : PassageView}
  {q : Charge}

/-- From the data on the aperture and on the helper to the record. -/
theorem helper_record (he : e.regime = reg D j) (hD : 0 < D) (hD1 : D ≤ 1) (hM0 : 0 < e.bound)
    (hk : e.kind = .positive ∨ e.kind = .negative) (hM : M + 1 ≤ e.bound)
    (hT : w.trace = balancedTrace z.code)
    (hS : Shape j D e.bound (· ≠ e.half) (labelPath z) w.base r P)
    (hP : Placed z w.base j r P (24*D + 4*e.bound + 20)) {grid : ℕ} (hg : (grid:ℝ) < windowInner j * r)
    (hl : w.label e = w.trace.label w.base e.half.coordinate)
    (hc : Cleared w.trace (w.label e) e.half.forward w.aperture
      (if e.half.forward then w.base + outerCut e r true else w.base - outerCut e r false) (12*D*P))
    (hDP : 10 ≤ D*P) (hw : w.charge = some q)
    (hnw : w.aperture.kind ≠ .initialWall)
    (hfit : (if w.aperture.kind = .survivor then .negative else w.aperture.kind) = e.kind)
    (hSh : Shape j (2*D) M (fun b => b.forward = true) (q.run.path q.tail) 0 r P)
    (hlen : ((j:ℝ)+2)*r < q.run.trace.steps.length) {coins : List Bool}
    (hrun : segmentFrom q.run.filling q.run.slot coins = some q.run.trace)
    (hper : (6*D+4*e.bound+10)*P < q.run.filling.1)
    (hmar : ∀ ccw, (D:ℝ)*P < q.before.margin (w.trace.fillingAt w.aperture.step) q.slot ccw)
    (hoff : |(q.offset : ℝ)| ≤ D/42000*P)
    (h0 : |(q.anchorDistance w.trace (w.label e + if e.kind = .positive then (seamNear e P : ℤ)
      else -(seamNear e P : ℤ)) true : ℝ) - seamNear e P| ≤ D/21000 * P)
    (h1 : |(q.anchorDistance w.trace (w.label e - if e.kind = .positive then (seamNear e P : ℤ)
      else -(seamNear e P : ℤ)) false : ℝ) - seamNear e P| ≤ D/21000 * P)
    (hseam : e.kind = .positive → ∃ l m, w.trace.seam w.aperture.step (w.label e) = (l,m) ∧
      seamFar e P ≤ m ∧ m + seamFar e P + 1 ≤ l.length ∧
      ∀ x y : ℕ, x ≤ y → y ≤ l.length → y - x ≤ seamFar e P + 1 →
        |((l.take y).sum : ℝ) - (l.take x).sum - (y-x : ℕ)| ≤ D/42000 * P) :
    RegularRecord e r P (passageRecord e r P w) ∧
      S20.Buffered e.regime r P (buffersOf e r P grid w) e.hasHelper (decide (e.kind ≠ .none)) false := by
  have hr0 : 0 < r := zero_lt_one.trans_le hP.time
  have hP0 : 0 < P := zero_lt_one.trans_le hP.unit
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hDP0 : 0 < D*P := mul_pos hD' hP0
  have hv : (e.regime.v : ℝ) = D/21 := by rw [he]; simp only [reg]; push_cast; rfl
  have hDe : (e.regime.D : ℝ) = D := by rw [he]; rfl
  have hse : (e.regime.separation : ℝ) = 3*D := by rw [he]; simp [reg]
  have hkn : e.kind ≠ .none := by rcases hk with h | h <;> rw [h] <;> simp
  have hkw : e.kind ≠ .initialWall := by rcases hk with h | h <;> rw [h] <;> simp
  have hh : e.hasHelper = true := by simpa [PassageCase.hasHelper] using hk
  obtain ⟨n1,n2,n3,n4,n5⟩ := seam_numbers he hD hP.unit hDP
  have hcut : helperOuterCut e r < q.run.trace.steps.length := by
    rw [helperOuter_eq he]
    have h2 := Nat.floor_le (mul_nonneg ((zero_lt_one.trans_le (outer_ge_one j)).le) hr0.le)
    have h3 : windowOuter j * r ≤ ((j:ℝ)+2)*r :=
      mul_le_mul_of_nonneg_right (by unfold windowOuter; linarith) hr0.le
    exact_mod_cast (h2.trans h3).trans_lt hlen
  constructor
  · refine main_regular he hT hS hP (fun b hb => hb.resolve_left hkn)
      (fun _ => half_large he hT hS hP hD hl hc) ?_ ?_
    · split_ifs with hp
      · obtain ⟨l,m,h2,h3,h4,h5⟩ := hseam hp
        exact seam_clause hp h2 n4 n5 h3 h4 (by rw [hv]; nlinarith) h5
      · simp only [passageRecord, hp, ite_false]
    · rw [ite_eq_left hh]
      exact helper_clause he hSh hr0 hP0 hD hD1 hM hh hw hcut.le h0 h1
  · refine half_buffered he hT hS hP hD hM0 rfl hg hkn ⟨hfit, fun _ => by rw [hw]; rfl⟩ hc
      (iff_of_false hkw hnw) (fun _ => ⟨q,hw,(helper_osc he hSh hr0 hP0 hD).1,?_,?_,?_,?_,?_⟩)
      (fun h => by rw [hh] at h; simp at h)
    · rw [hv]; refine hoff.trans_lt ?_; nlinarith
    · rw [hDe]; exact hmar false
    · rw [hDe]; exact hmar true
    · exact not_lt.2 hcut.le
    · have hB : (recordBound e P : ℝ) < e.bound*P + 1 := Nat.ceil_lt_add_one (by positivity)
      have hle : ((3*D + 2*e.bound + 4)*P : ℝ) < ((leastOn 0 (helperOuterCut e r)
          (fun u => q.run.trace.height u - q.run.trace.floor u) 0 : ℤ) : ℝ) := by
        refine lt_leastOn (fun u _ hu => ?_) (Or.inl (Nat.zero_le _))
        have h2 := helper_width hrun (hu.trans_lt hcut)
        have h3 : (q.run.filling.1 : ℝ) ≤ 2 * (((q.run.trace.height u - q.run.trace.floor u : ℤ) : ℝ) + 1) := by
          exact_mod_cast h2
        nlinarith [hP.unit]
      rw [hse]
      push_cast at hle ⊢
      nlinarith [hP.unit]

end Record

end CriticalFK.P580
