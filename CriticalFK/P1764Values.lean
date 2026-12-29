import CriticalFK.P703Profiles
import CriticalFK.P1315Value
import CriticalFK.P1704Marks
import CriticalFK.P539Common
import CriticalFK.P557Record
import CriticalFK.P418Finite

/-! P1764: the profiles of one sequence of finite maps in two charts. If the placements are uniformly close, the profiles
agree, also when the maps have other marks: then the two uniformizations differ by a conformal map of the sphere, which
does not change extremal lengths. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open S15 I01 ST1 P1704

/-- **Extremal length in two uniformizations of one map.** -/
theorem EL_unif {n : ℕ+} {σ : Rotation n} (u : FlagSphere σ ≃ₜ ST1.Sphere) (hu : IsConformalUniformization σ u)
    (u' : FlagSphere σ ≃ₜ ST1.Sphere) (hu' : IsConformalUniformization σ u') {Γ Δ : Set (Curve ST1.Sphere)}
    (h : ∀ γ : Curve ST1.Sphere, γ ∈ Γ ↔ (⟨u.symm.trans u', (u.symm.trans u').continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ ∈ Δ) :
    extremalLength roundArea Δ = extremalLength roundArea Γ := by
  have hk : P1315.Keeps σ σ (id : ST1.Flag n → ST1.Flag n) id := fun _ _ _ h => h
  have hm : ∀ y, P1315.move σ (id : ST1.Flag n → ST1.Flag n) id y = y := fun y => by
    obtain ⟨t, p, rfl⟩ := P1315.exists_flag y
    exact P1315.move_apply hk t p
  obtain ⟨c, hc⟩ := P1315.move_chart hk hk u hu u' hu' isOpen_univ (fun t _ => ⟨t, rfl⟩)
  have hc' : ∀ y, c.g y = u' (u.symm y) := fun y => (hc y (mem_univ _)).trans (by rw [hm])
  refine c.extremalLength_eq P30.exists_density_round P30.exists_density_round ?_ ?_
  · intro γ hγ
    exact ⟨_, (h γ).1 hγ, fun s _ _ => ⟨mem_univ _, (hc' _).symm⟩⟩
  · intro η hη
    let γ : Curve ST1.Sphere := (⟨u'.symm.trans u, (u'.symm.trans u).continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp η
    have e : ∀ s, u' (u.symm (γ s)) = η s := fun s => by
      change u' (u.symm (u (u'.symm (η s)))) = _
      rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
    refine ⟨γ, (h γ).2 ?_, fun s _ _ => ⟨mem_univ _, ((hc' _).trans (e s)).symm⟩⟩
    convert hη using 1
    exact ContinuousMap.ext e

/-- The finite map of a sample. -/
abbrev mapOf (z : PalmSample) : Σ k : ℕ, FiniteSample k := ⟨z.1, z.2.1⟩

/-- A walk is the picture of a walk in the flag surface, which does not read the marks. -/
theorem walk_point (z : PalmSample) (w : WalkCode) (t : ℝ) : ∃ y : FlagSphere (representative z.2.1.1.1).1.val,
    ∀ m : Marks z, walkPoint (mapOf (remark z m)).2 w t = ST4.uniformization (representative z.2.1.1.1).1 m y := by
  have hv : ∀ v : S19.FiniteDart z.1, ∃ y : FlagSphere (representative z.2.1.1.1).1.val, ∀ m : Marks z,
      vertexLocation (mapOf (remark z m)).2 v = ST4.uniformization (representative z.2.1.1.1).1 m y :=
    fun v => ⟨vertexPoint _ ((vertexGraph (representative z.2.1.1.1).1.val).connectedComponentMk v), fun m => rfl⟩
  have he : ∀ d s, ∃ y : FlagSphere (representative z.2.1.1.1).1.val, ∀ m : Marks z,
      edgePoint (mapOf (remark z m)).2 d s = ST4.uniformization (representative z.2.1.1.1).1 m y := fun d s =>
    ⟨if s ≤ 1/2 then flagInclusion _ (dartOf z.1 d, false) (edgeTriangle (2*s))
      else flagInclusion _ (across (representative z.2.1.1.1).1.val 0 (dartOf z.1 d, false)) (edgeTriangle (2-2*s)), fun m => rfl⟩
  by_cases h1 : w.steps.isEmpty
  · exact (hv (dartOf z.1 w.start)).imp fun y hy m => (ite_eq_left h1).trans (hy m)
  by_cases h2 : t ≤ 0
  · exact (he _ _).imp fun y hy m => ((ite_eq_right h1).trans (ite_eq_left h2)).trans (hy m)
  by_cases h3 : 1 ≤ t
  · exact (hv (dartOf z.1 (w.at w.steps.length))).imp fun y hy m => ((ite_eq_right h1).trans ((ite_eq_right h2).trans (ite_eq_left h3))).trans (hy m)
  · exact (he _ _).imp fun y hy m => ((ite_eq_right h1).trans ((ite_eq_right h2).trans (ite_eq_right h3))).trans (hy m)

theorem unif_conformal (z : PalmSample) : IsConformalUniformization (representative z.2.1.1.1).1.val (P539.unif z) := by
  have h := (P418.uniformization_spec (representative z.2.1.1.1).1 z.2.1.1.2).1
  rwa [show (P539.unif z : _ → ST1.Sphere) = ST4.uniformization (representative z.2.1.1.1).1 z.2.1.1.2 from
    funext (P539.unif_eq z)]

section values
variable {z : ℕ → PalmSample} {m : ∀ j, Marks (z j)}

/-- The change of the frame at one stage. -/
def frame (z : ℕ → PalmSample) (m : ∀ j, Marks (z j)) (j : ℕ) : ST1.Sphere ≃ₜ ST1.Sphere :=
  (P539.unif (z j)).symm.trans (P539.unif (remark (z j) (m j)))

/-- **The values with other marks are the values in the moved chart.** -/
theorem values_remark {T : CostUnits} (hT : T.Positive) (f : ℕ → C(ST1.Sphere, ST1.Sphere)) (j : ℕ) :
    valuesOf (fun j => mapOf (remark (z j) (m j))) f T j =
      valuesOf (fun j => mapOf (z j)) (fun j => (f j).comp ⟨frame z m j, (frame z m j).continuous⟩) T j := by
  have hw : ∀ w t, walkPoint (mapOf (remark (z j) (m j))).2 w t = frame z m j (walkPoint (mapOf (z j)).2 w t) := fun w t => by
    obtain ⟨y, hy⟩ := walk_point (z j) w t
    have h1 := hy (m j)
    have h2 : walkPoint (mapOf (z j)).2 w t = _ := hy (z j).2.1.1.2
    rw [h1, h2]
    change _ = P539.unif (remark (z j) (m j)) ((P539.unif (z j)).symm (ST4.uniformization (representative (z j).2.1.1.1).1 (z j).2.1.1.2 y))
    have h3 : (P539.unif (z j)).symm (ST4.uniformization (representative (z j).2.1.1.1).1 (z j).2.1.1.2 y) = y :=
      (Homeomorph.symm_apply_eq (P539.unif (z j))).2 (P539.unif_eq (z j) y).symm
    refine Eq.trans ?_ (congrArg (P539.unif (remark (z j) (m j))) h3).symm
    exact (P539.unif_eq (remark (z j) (m j)) y).symm
  have e : ∀ w, (fun t => f j (walkPoint (mapOf (remark (z j) (m j))).2 w t)) =
      fun t => f j (frame z m j (walkPoint (mapOf (z j)).2 w t)) := fun w => funext fun t => congrArg (f j) (hw w t)
  funext a q k
  refine Prod.ext ?_ ?_
  · refine le_antisymm (P703.cost_le (W := fun _ => WalkCode) (fun w hw' => ?_) rfl) (P703.cost_le (W := fun _ => WalkCode) (fun w hw' => ?_) rfl)
    · exact ⟨hw'.1, (congrArg (tests q k).Reads (e w)).mpr hw'.2⟩
    · exact ⟨hw'.1, (congrArg (tests q k).Reads (e w)).mp hw'.2⟩
  · change extremalLength (ENNReal.ofReal (T.length a j) • roundArea) _ = extremalLength (ENNReal.ofReal (T.length a j) • roundArea) _
    rw [P557.extremalLength_unit _ (hT a j).2, P557.extremalLength_unit _ (hT a j).2]
    congr 1
    exact EL_unif _ (unif_conformal (z j)) _ (unif_conformal (remark (z j) (m j))) fun γ => Iff.rfl

end values

/-- Profiles in two charts which are uniformly close. -/
theorem profiles_close {X : ℕ → Σ k : ℕ, FiniteSample k} {f g : ℕ → C(ST1.Sphere, ST1.Sphere)} (T : CostUnits)
    (hf : P703.Homeos f) (hg : P703.Homeos g) (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z, dist (f j z) (g j z) ≤ ε) :
    profilesOf X f T = profilesOf X g T := by
  have pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k => by
    rw [sub_pos]; apply one_div_lt_one_div_of_lt <;> push_cast <;> [positivity; linarith]
  have one : ∀ {f g : ℕ → C(ST1.Sphere, ST1.Sphere)}, P703.Homeos f → P703.Homeos g →
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ z, dist (f j z) (g j z) ≤ ε) → ∀ a q k, ∀ᶠ j in atTop,
        (valuesOf X f T j a q k).1 ≤ (valuesOf X g T j a q (k + 1)).1 ∧ (valuesOf X f T j a q k).2 ≤ (valuesOf X g T j a q (k + 1)).2 :=
    fun hf hg h a q k => (h _ (pos k)).mono fun j hj => P703.values_le (X := X) T a q hf hg hj
  have h1 := one hf hg h
  have h2 := one hg hf fun ε hε => (h ε hε).mono fun j hj z => (dist_comm _ _).trans_le (hj z)
  funext a q
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun k => ?_)
  · exact le_iSup_of_le (k + 1) (liminf_le_liminf ((h1 a q k).mono fun _ h => h.1))
  · exact le_iSup_of_le (k + 1) (liminf_le_liminf ((h2 a q k).mono fun _ h => h.1))
  · exact le_iSup_of_le (k + 1) (limsup_le_limsup ((h1 a q k).mono fun _ h => h.1))
  · exact le_iSup_of_le (k + 1) (limsup_le_limsup ((h2 a q k).mono fun _ h => h.1))
  · exact le_iSup_of_le (k + 1) (liminf_le_liminf ((h1 a q k).mono fun _ h => h.2))
  · exact le_iSup_of_le (k + 1) (liminf_le_liminf ((h2 a q k).mono fun _ h => h.2))
  · exact le_iSup_of_le (k + 1) (limsup_le_limsup ((h1 a q k).mono fun _ h => h.2))
  · exact le_iSup_of_le (k + 1) (limsup_le_limsup ((h2 a q k).mono fun _ h => h.2))

/-- **Profiles of one sequence of maps, with two choices of marks and two charts.** -/
theorem profiles_frames {z : ℕ → PalmSample} {m : ∀ j, Marks (z j)}
    {K H : ∀ j, FlagSphere (representative (z j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {f f' : ℕ → C(ST1.Sphere, ST1.Sphere)}
    (hf : ∀ j y, f j (P539.unif (z j) y) = K j y) (hf' : ∀ j y, f' j (P539.unif (remark (z j) (m j)) y) = H j y)
    {T : CostUnits} (hT : T.Positive) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y, dist (K j y) (H j y) < ε) :
    profilesOf (fun j => mapOf (remark (z j) (m j))) f' T = profilesOf (fun j => mapOf (z j)) f T := by
  let g : ℕ → C(ST1.Sphere, ST1.Sphere) := fun j => (f' j).comp ⟨frame z m j, (frame z m j).continuous⟩
  have hv := fun j => values_remark (z := z) (m := m) hT f' j
  have e1 : profilesOf (fun j => mapOf (remark (z j) (m j))) f' T = profilesOf (fun j => mapOf (z j)) g T := by
    funext a q
    have v1 : ∀ k j, (placedPassage (fun j => mapOf (remark (z j) (m j))) f' (T.passage a)).value j q k =
        (placedPassage (fun j => mapOf (z j)) g (T.passage a)).value j q k := fun k j =>
      congrArg Prod.fst (congrFun (congrFun (congrFun (hv j) a) q) k)
    have v2 : ∀ k j, (placedLength f' (T.length a)).value j q k = (placedLength g (T.length a)).value j q k := fun k j =>
      congrArg Prod.snd (congrFun (congrFun (congrFun (hv j) a) q) k)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact iSup_congr fun k => congrArg (fun s : ℕ → ℝ≥0∞ => liminf s atTop) (funext (v1 k))
    · exact iSup_congr fun k => congrArg (fun s : ℕ → ℝ≥0∞ => limsup s atTop) (funext (v1 k))
    · exact iSup_congr fun k => congrArg (fun s : ℕ → ℝ≥0∞ => liminf s atTop) (funext (v2 k))
    · exact iSup_congr fun k => congrArg (fun s : ℕ → ℝ≥0∞ => limsup s atTop) (funext (v2 k))
  have ef : ∀ j w, f j w = K j ((P539.unif (z j)).symm w) := fun j w => by
    rw [← hf j, Homeomorph.apply_symm_apply]
  have eg : ∀ j w, g j w = H j ((P539.unif (z j)).symm w) := fun j w => hf' j _
  rw [e1]
  refine profiles_close T (fun j => ⟨(P539.unif (z j)).symm.trans (H j), eg j⟩) (fun j => ⟨(P539.unif (z j)).symm.trans (K j), ef j⟩)
    fun ε hε => (h ε hε).mono fun j hj w => ?_
  rw [ef, eg, dist_comm]
  exact (hj _).le

end CriticalFK.P1764
