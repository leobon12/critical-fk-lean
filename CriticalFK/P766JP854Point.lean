import CriticalFK.P766JContin

/-! Copy of `P854Point` for the path `jumpReadout` (P766).
P854: at the passage everything which is seen before it is read from the other view (one sample). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J.P854
open CriticalFK.P470
open S05 S07 S11 S44 P470
open F04 (positiveQuadrant)

/-- The lengths of the other view, and its passage. -/
def L (p : CutSample) : LengthPath := (pinchRun 2 p.1 p.2).lengths
def hO (a : Bool) (r : ℝ) (z : Split) (p : CutSample) : ℝ≥0∞ := hit (!a) (frO a r z) (L p)
/-- The path of the first view up to the passage, read from the other view. -/
def mO (a : Bool) (r : ℝ) (z : Split) (p : CutSample) : LengthPath := mir a (r * sideValue z a) (hO a r z p).toNNReal (L p)
/-- The `n`-th cut of the other view is the remaining disk. -/
def IO (a : Bool) (r : ℝ) (z : Split) (n : ℕ) (p : CutSample) : Prop :=
  ∃ ch, rawCut 2 p.1 p.2 n = some ch ∧ ch.positive = false ∧ ch.side = !a ∧ (base p.1 p.2 ch.time : ℝ≥0∞) = hO a r z p
/-- The remaining disk, if it is the `n`-th cut. -/
def dO (z : Split) (n : ℕ) (p : CutSample) : MarkedD := (rawCut 2 p.1 p.2 n).elim p.1 fun ch =>
  ((ch.disk.1, incomingPrime p.1 p.2 ch), primePreimage ch.chart (lab (ratio z) p.1.1))
/-- The weight, read from the other view. -/
def WO (a : Bool) (r : ℝ) (z : Split) {n : ℕ} (τ : Tst n) (p : CutSample) : ℝ≥0∞ :=
  τ.θ (mO a r z p) * ∏ i, if (τ.p (mO a r z p) i).1 < (hO a r z p).toNNReal then jumpPayload (pinchRun 2 p.1 p.2) (τ.p (mO a r z p) i) (τ.G i)
    else postValue (pinchRun 2 p.1 p.2) (hO a r z p).toNNReal fun d => τ.G i d.1

theorem fr_mir {a : Bool} {r c : ℝ} {V V' : LengthPath} {e : ℝ≥0} (h : IsHit a r V e) (k : Agree e (mir a c e V') V) : fr a r V = mir a c e V' := by
  unfold fr
  rw [hit_eq.2 h, ENNReal.toNNReal_coe]
  refine Subtype.ext (funext fun t => ?_)
  rcases lt_or_ge t e with ht | ht
  · exact (glueL_lt ht).trans (k t ht.le).symm
  · refine (glueL_ge ht).trans ?_
    show V.val e = _
    rw [← k e le_rfl]
    unfold mir
    rw [glueL_ge ht, glueL_ge le_rfl]; rfl

section
variable {a : Bool} {r : ℝ} {z : ℝ × ℝ} {ω : S05.D × Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}

/-- The cut sample of the other view. -/
abbrev pO (a : Bool) (r : ℝ) (z : Split) (ω : S05.D × Fld dWin) : CutSample := S44.signedSample 0 (inp (ratio (cutT a r z)) ω)

theorem point (h0 : 0 < r) (h1 : r < 1) (hz : z ∈ positiveQuadrant) (Q : Dbl z (cutT a r z) ω n n₂ ch ch₂ t t₂) :
    IO a r z n (pO a r z ω) ∧ (∀ m, IO a r z m (pO a r z ω) → m = n) ∧ fr a r (Ln (inp (ratio z) ω)) = mO a r z (pO a r z ω) ∧
      cS a r (inp (ratio z) ω) = dO z n (pO a r z ω) ∧ cK a r (inp (ratio z) ω) = kF n (pO a r z ω).1 (pO a r z ω).2 ω.2 ∧
      ∀ (N : ℕ) (τ : Tst N), τ.Closed (hit a r) → τ.Ok (hit a r) → τ.W (ex (inp (ratio z) ω)) = WO a r z τ (pO a r z ω) := by
  have P := Q.pair
  obtain ⟨e1, -, -, e4, e5⟩ := Q.at h0 h1 hz
  set e := base (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) t with he
  obtain ⟨hi, A⟩ := Q.sep h0 h1 hz he
  have eh : hO a r z (pO a r z ω) = e := hit_eq.2 A.hit'
  have em : mO a r z (pO a r z ω) = mir a (r * sideValue z a) e (Ln (inp (ratio (cutT a r z)) ω)) := by
    unfold mO; rw [eh, ENNReal.toNNReal_coe]; rfl
  have hcut : rawCut 2 (pO a r z ω).1 (pO a r z ω).2 n = some ch := P.fork.cut
  have hb : base (pO a r z ω).1 (pO a r z ω).2 ch.time = e := P.base_eq.symm
  have hs : ch.side = !a := by rw [P.side', hi]
  refine ⟨⟨ch, hcut, P.fork.neg, hs, by rw [hb, eh]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m ⟨c, k1, -, k3, k4⟩
    have R := P.raw'
    refine R.uniq m n c ch k1 hcut ?_ (k3.trans hs.symm)
    rw [eh, ENNReal.coe_inj] at k4
    rw [← R.coe, ← R.coe]
    exact congrArg NNReal.toReal (k4.trans hb.symm)
  · rw [em]; exact fr_mir A.hit A.agree
  · rw [e4]; unfold dO; rw [hcut]; rfl
  · rw [e5]; unfold kF; rw [hcut]; rfl
  · intro N τ hC hO'
    obtain ⟨c1, c2⟩ := hC _ _ e e1 A.agree.symm
    unfold WO Tst.W
    rw [em, eh, ENNReal.toNNReal_coe, c1, c2]
    by_cases hθ : τ.θ (Ln (inp (ratio z) ω)) = 0
    · rw [show τ.θ (ex (inp (ratio z) ω)).lengths = 0 from hθ, zero_mul, zero_mul]
    obtain ⟨s, hs1, -, -, hj⟩ := hO' _ hθ
    obtain rfl : s = e := ENNReal.coe_injective (hs1.symm.trans e1)
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    obtain ⟨-, j2, j3⟩ := hj i
    change jumpPayload _ (τ.p (Ln (inp (ratio z) ω)) i) _ = _
    generalize τ.p (Ln (inp (ratio z) ω)) i = q at j2 j3 ⊢
    obtain ⟨u, b⟩ := q
    change u ≤ e at j2
    change sideValue (S05.jump (Ln (inp (ratio z) ω)) u) b ≠ 0 at j3
    show _ = if u < e then _ else _
    split_ifs with hu
    · exact P.pay_lt hu b (τ.iG i)
    · obtain rfl : u = e := le_antisymm j2 (not_lt.1 hu)
      have hba : b = a := by
        by_contra hc
        have : b = !a := by cases a <;> cases b <;> simp_all
        rw [this] at j3
        exact j3 A.jumpA
      rw [hba]
      have k := P.pay_at Q.pair' he (τ.G i)
      rw [hi] at k
      exact k

end
end CriticalFK.P766.J.P854
