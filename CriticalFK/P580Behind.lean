import CriticalFK.P580Record

/-! P580: a late base whose reading shows a helper next to the target has a regular buffered record
(pp. 184--187). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P580
open I01 F14 S19 P587 S20

variable {c : ScaleParameters} {s : ℕ → LargeParameters} {e : PassageCase} {D : ℚ} {j n : ℕ}
  {a : Fin c.moment} {z : (HelperSample × (Fin c.moment → ℤ)) × ℤ}

/-- The slots behind the aperture of a late base. -/
theorem late_slots (he : e.regime = reg D j) (hD : 0 < D) (hR : Ready c s e j n a z)
    (hk : e.kind = if e.half.forward then .negative else .positive)
    (hz : z.1.1.main.1 = (s n).p) (hbad : z ∉ BadRing c s (D+2) (D/42000) n)
    (hDP : 10 ≤ D * levelPerimeter c (s n) z.2) {A : Aperture}
    (hAd : A = readAperture z.1.1 z.1.2 (levelTime c (s n) z.2) a e.half.coordinate (!e.half.forward))
    (hA : ¬ (A.kind = .none ∨ A.kind = .initialWall)) {y : ℕ}
    (hy : z.1.1.trace.apertureSlot A.step (z.1.1.trace.label (z.1.2 a).toNat e.half.coordinate) = some y)
    (hJ : 0 < (z.1.1.trace.fillingAt A.step).1) :
    (if A.kind = .survivor then .negative else A.kind) = e.kind ∧
    (∃ s₁ s₂ : ℕ, Slots z.1.1.trace A.step (z.1.1.trace.fillingAt A.step).1
        (z.1.1.trace.label (z.1.2 a).toNat e.half.coordinate)
        (if e.kind = .positive then (seamNear e (levelPerimeter c (s n) z.2) : ℤ)
          else -(seamNear e (levelPerimeter c (s n) z.2) : ℤ)) y s₁ s₂ ∧
      |(s₁:ℝ) - seamNear e (levelPerimeter c (s n) z.2)| ≤ D/42000 * levelPerimeter c (s n) z.2 ∧
      |(s₂:ℝ) - seamNear e (levelPerimeter c (s n) z.2)| ≤ D/42000 * levelPerimeter c (s n) z.2) ∧
    (e.kind = .positive → ∃ l m, z.1.1.trace.seam A.step
        (z.1.1.trace.label (z.1.2 a).toNat e.half.coordinate) = (l,m) ∧
      seamFar e (levelPerimeter c (s n) z.2) ≤ m ∧
      m + seamFar e (levelPerimeter c (s n) z.2) + 1 ≤ l.length ∧
      ∀ x y : ℕ, x ≤ y → y ≤ l.length → y - x ≤ seamFar e (levelPerimeter c (s n) z.2) + 1 →
        |((l.take y).sum : ℝ) - (l.take x).sum - (y-x : ℕ)| ≤ D/42000 * levelPerimeter c (s n) z.2) := by
  have hc := hR.cleared
  rw [view_read hR, ← hAd, show (e.regime.D : ℝ) = D by rw [he]; rfl] at hc
  change Cleared z.1.1.trace (z.1.1.trace.label (z.1.2 a).toNat e.half.coordinate) _ _ _ _ at hc
  have hP := hR.place.unit
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨n1,n2,n3,n4,n5⟩ := seam_numbers he hD hP hDP
  have hB : (seamNear e (levelPerimeter c (s n) z.2) : ℝ) + 2 ≤ 12*D*levelPerimeter c (s n) z.2 := by
    nlinarith
  have hfB : (seamFar e (levelPerimeter c (s n) z.2) : ℝ) + 1 ≤ 12*D*levelPerimeter c (s n) z.2 := by
    nlinarith
  cases hf : e.half.forward with
  | true =>
    rw [hf] at hk hc hAd
    simp only [ite_true] at hk hc
    obtain ⟨h1,h2⟩ := loss_view z.1.1.main rfl hB hA hy hc hAd
    refine ⟨?_, ⟨seamNear e (levelPerimeter c (s n) z.2),seamNear e (levelPerimeter c (s n) z.2),?_,?_,?_⟩,
      fun h => by rw [hk] at h; simp at h⟩
    · rcases h1 with h1 | h1 <;> rw [h1, hk] <;> simp
    · rw [hk]; simp only [reduceCtorEq, ite_false]; exact h2
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_self, abs_zero]; positivity
  | false =>
    rw [hf] at hk hc hAd
    simp only [Bool.false_eq_true, ite_false] at hk hc
    obtain ⟨f1,f2,-,-⟩ := hc.past rfl
    have f2' := f2 (fun h => hA (Or.inr h))
    have hlast : A.step + 1 < z.1.1.trace.steps.length := by
      have h3 := hR.place.right
      have h4 : (0:ℝ) ≤ windowOuter j * levelTime c (s n) z.2 :=
        mul_nonneg (zero_lt_one.trans_le (outer_ge_one j)).le (zero_lt_one.trans_le hR.place.time).le
      have h5 : ((z.1.2 a).toNat : ℝ) < z.1.1.main.word.length := by
        have : (((z.1.2 a).toNat : ℤ) : ℝ) = ((z.1.2 a).toNat : ℝ) := Int.cast_natCast _
        linarith
      have h6 : z.1.1.trace.steps.length = z.1.1.main.word.length := main_length _
      have h7 : (z.1.2 a).toNat < z.1.1.main.word.length := by exact_mod_cast h5
      omega
    obtain ⟨h1,h2,h3⟩ := ring_view z.1.1.main rfl hB hA hy hc hAd hJ n4 hfB
      (fun side runs hx l hl x y hxy hyl hlen => good_chunk hl (ring_good hz hbad hx hlast) hxy hyl (by
        have : ((y-x : ℕ) : ℝ) ≤ seamFar e (levelPerimeter c (s n) z.2) + 1 := by exact_mod_cast hlen
        nlinarith))
    rw [hk]
    simp only [ite_true, true_implies]
    exact ⟨by rw [h1]; simp,h2,h3⟩

theorem cast_err {x s near : ℕ} {σ : ℤ} {E : ℝ} (h : (x:ℤ) = s + σ) (h1 : |(s:ℝ) - near| ≤ E)
    (h2 : |(σ:ℝ)| ≤ E) : |(x:ℝ) - near| ≤ 2*E := by
  have h' : (x:ℝ) = s + σ := by exact_mod_cast h
  rw [h', show (s:ℝ) + σ - near = (s - near) + σ by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- The whole record of a late base. -/
theorem helper_late (he : e.regime = reg D j) (hD : 0 < D) (hD1 : D ≤ 1) (hM0 : 0 < e.bound)
    (hk : e.kind = if e.half.forward then .negative else .positive) {M : ℝ} (hM : M + 1 ≤ e.bound)
    (hR : Ready c s e j n a z) (hz : z.1.1.main.1 = (s n).p)
    (hbad : z ∉ BadRing c s (D+2) (D/42000) n) (hDP : 10 ≤ D * levelPerimeter c (s n) z.2)
    {g : ℕ → HelperReading} (hg : ∀ k, g k = helperReading z.1.1 z.1.2 (levelTime c (s n) z.2)
      (levelPerimeter c (s n) z.2) a e.half.coordinate (!e.half.forward) k)
    (hav : (g e.prescription).available = true)
    (hsh : ∀ (X : IntegerPath) (t : ℤ), observeTangent X t (levelTime c (s n) z.2)
      (levelPerimeter c (s n) z.2) = (g e.prescription).record →
        Shape j (2*D) M (fun b => b.forward = true) X t (levelTime c (s n) z.2) (levelPerimeter c (s n) z.2))
    (hper : ENNReal.ofReal (6*D+4*e.bound+10) < (g e.prescription).perimeter)
    (hex : ENNReal.ofReal (j+2) < (g e.prescription).executed)
    (hseed : (g e.prescription).seedDistance < ENNReal.ofReal (D/42000))
    (hcons : ∀ k < e.prescription, ENNReal.ofReal (3*D) < (g k).consumption) :
    z ∈ Recorded c s a e n := by
  have hr0 : 0 < levelTime c (s n) z.2 := zero_lt_one.trans_le hR.place.time
  have hP1 := hR.place.unit
  have hP0 : 0 < levelPerimeter c (s n) z.2 := zero_lt_one.trans_le hP1
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hb' : (0:ℝ) < e.bound := by exact_mod_cast hM0
  have hDe : (e.regime.D : ℝ) = D := by rw [he]; rfl
  have hkn : e.kind ≠ .none := by rw [hk]; split_ifs <;> simp
  rw [hg] at hav hsh hper hex hseed
  obtain ⟨q,hq,hrec,hperq,hexq,hsd⟩ := available_read hav
  obtain ⟨hqA,hqk,hqs,hqb,hqp,hqr⟩ := charge_data hq
  rw [hperq, ← ENNReal.ofReal_natCast] at hper
  rw [hexq, ← ENNReal.ofReal_natCast] at hex
  rw [hsd] at hseed
  have hper' := div_lt hP0 hper
  have hex' := div_lt hr0 hex
  have hy0 := alive_zero _ _ _ e.prescription (y := q.slot) (by
    change ((helperPolygons z.1.1 z.1.2 q.aperture.step e.prescription).place q.slot).isSome
    rw [← hqb, hqp]; rfl)
  have hcons' : ∀ k < e.prescription, ENNReal.ofReal (3*D) <
      consumptionDistance z.1.1 z.1.2 q.aperture.step k q.slot /
        ENNReal.ofReal (levelPerimeter c (s n) z.2) := by
    intro k hk'
    have := hcons k hk'
    rw [hg, consumption_read (by rw [← hqA]; exact hqk) (by rw [← hqA]; exact hqs), ← hqA] at this
    exact this
  obtain ⟨n1,n2,n3,n4,n5⟩ := seam_numbers he hD hP1 hDP
  obtain ⟨hfit,⟨s₁,s₂,hsl,hs1,hs2⟩,hseam⟩ := late_slots he hD hR hk hz hbad hDP hqA hqk hqs (by omega)
  have hDP3 : (0:ℝ) ≤ 3*D*levelPerimeter c (s n) z.2 := by positivity
  have hf1 := Nat.floor_le hDP3
  have hf2 := Nat.lt_floor_add_one (3*D*levelPerimeter c (s n) z.2)
  set K := ⌊3*D*levelPerimeter c (s n) z.2⌋₊ with hKd
  obtain ⟨a1,a2⟩ := abs_le.1 hs1
  obtain ⟨a3,a4⟩ := abs_le.1 hs2
  obtain ⟨hma,hoff,σ,hσ,hanch⟩ := anchor_facts (H := z.1.1.trace.label (z.1.2 a).toNat e.half.coordinate)
    (M := K) hqb hqp hqr hcons' hseed hP0 hf1 (by nlinarith) (by
      have : (2*(K:ℝ)) < q.run.filling.1 := by nlinarith
      exact_mod_cast this)
  obtain ⟨g1,g2⟩ := hanch _ s₁ s₂ hsl (by
      have : (s₁:ℝ) ≤ K := by nlinarith
      exact_mod_cast this) (by
      have : (s₂:ℝ) ≤ K := by nlinarith
      exact_mod_cast this) (by nlinarith) (by nlinarith)
  obtain ⟨b1,b2⟩ := abs_le.1 hσ
  have hwA := view_read hR
  rw [← hqA] at hwA
  have hS := hR.shape
  have hPl := hR.place
  have hcl := hR.cleared
  rw [hDe] at hS hPl hcl
  obtain ⟨hF,hT⟩ := P574.run_some hqr
  refine helper_record (w := actualView e (levelTime c (s n) z.2) a z.1) he hD hD1 hM0
    (by rw [hk]; split_ifs <;> simp) hM rfl hS hPl hR.grid rfl hcl hDP ((charge_view hR hkn).trans hq)
    (by rw [hwA]; exact fun h => hqk (Or.inr h)) (by rw [hwA]; exact hfit)
    (hsh _ _ hrec.symm) hex' hT hper' (fun ccw => ?_) hoff ?_ ?_ (by rw [hwA]; exact hseam)
  · rw [hwA]
    have h1 : (K:ℝ) ≤ q.before.margin (z.1.1.trace.fillingAt q.aperture.step) q.slot ccw := by
      exact_mod_cast hma ccw
    refine lt_of_lt_of_le ?_ h1
    nlinarith
  · exact (cast_err (σ := -σ) (g1.trans (sub_eq_add_neg _ _)) hs1 (by rw [Int.cast_neg, abs_neg]; exact hσ)).trans
      (le_of_eq (by ring))
  · exact (cast_err g2 hs2 hσ).trans (le_of_eq (by ring))

end CriticalFK.P580
