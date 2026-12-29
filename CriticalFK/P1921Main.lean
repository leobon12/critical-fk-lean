import CriticalFK.P1921Steps
import CriticalFK.P1921Head
import CriticalFK.P1921Back

/-! P1921: `H22.Gap2`: key, hidden data and nuisance data are coordinates of a class, and its weight is a product. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem list_callers (F : S12.Address → ℝ≥0∞) : ((callers c).map F).prod = ∏ a ∈ (callers c).toFinset, F a :=
  (List.prod_toFinset F (callers_nodup c)).symm

theorem entW_ok (a : S12.Address) (t : ℕ) : entW c x a t ≠ 0 ∧ entW c x a t ≠ ⊤ := by
  unfold entW
  split_ifs
  · have h1 := P75.cStar_pos
    have h2 := P1598.f_pos (stepAt c x a t).1.child
    exact ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top⟩
  · exact ⟨one_ne_zero, ENNReal.one_ne_top⟩

namespace St
variable (G : St c P m x)
include G

/-- All callers together. -/
theorem all_callers : (((chartCode c x P m).2.map fun q => (q.map callerMass).getD 1).prod) =
    (((chartCode c x P m).2.map fun q => (q.map P1751.frameMass).getD 1).prod) *
      (∏ i : Fin c.key.schema.sweeps, ((sweepItems c x P m i).map P1598.mk).prod) *
      (∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), gj c x P m j) *
      ∏ q ∈ Finset.range (rq c).length, if retainedTerminal c.key.requests q = true then diskMass (termDisk c x P m q) else 1 := by
  unfold chartCode
  dsimp only
  rw [List.map_map, List.map_map, list_callers, list_callers, ← G.all_disks]
  set E := ∏ a ∈ (callers c).toFinset, ∏ t ∈ Finset.range (stopStep c x P m a), entW c x a t with hE
  have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun t _ => (entW_ok a t).1
  have hEt : E ≠ ⊤ := ENNReal.prod_ne_top fun a _ => ENNReal.prod_ne_top fun t _ => (entW_ok a t).2
  rw [← ENNReal.mul_left_inj hE0 hEt]
  have h1 := G.all_steps
  rw [← hE] at h1
  calc _ = ∏ a ∈ (callers c).toFinset, (((fun q : Option CallerCode => (q.map P1751.frameMass).getD 1) ∘ fun a => (mosaicCaller x a).map fun d =>
        codeOf x.2.1 d (stopStep c x P m a) (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))) a *
        (∏ t ∈ Finset.range (stopStep c x P m a), stW c x a t) * diskMass (restOf c x P m a)) := by
        rw [hE, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a ha => ?_
        have ha := List.mem_toFinset.1 ha
        obtain ⟨d, hd⟩ := G.caller ha
        simp only [Function.comp_apply, hd, Option.map_some, Option.getD_some]
        exact G.caller_mass ha hd _ _
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1]
        ring

/-- One sweep. -/
theorem sweep_split (i : Fin c.key.schema.sweeps) : ((sweepItems c x P m i).map P1598.mk).prod = sweepVal c x P m i *
    (if c.sweepRetained i.val then (if (P1751.npart c P m x).1 i = [] then 1 else 0) else
      P1751.decorationLaw ((actualSweep x P c.key.requests m i.val).map Prod.fst) ((P1751.npart c P m x).1 i)) := by
  unfold sweepVal
  by_cases h : c.sweepRetained i.val
  · simp only [P1751.npart, h, ite_true, mul_one]
  · simp only [P1751.npart, h, ite_false, actual_items, List.map_map, Function.comp_def, List.map_id']
    unfold P1751.decorationLaw
    rw [ite_eq_left (by simp)]
    have hg : ∀ z ∈ sweepItems c x P m i, P1116.Good z := fun z hz => mem_sweepItems hz
    generalize sweepItems c x P m i = l at hg
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.prod_cons, List.zip_cons_cons]
      rw [ih fun w hw => hg w (List.mem_cons_of_mem _ hw), ← word_weight (hg z List.mem_cons_self)]
      ring

/-- One slice. -/
theorem slice_split (j : Fin c.key.schema.chunks) :
    (if P1751.IsHead c j.val then bias (actualChunkRuns x P c.key.requests m j) else 1) * gj c x P m j =
      (if c.chunkRetained j ∧ P1751.IsHead c j.val then bias (actualChunkRuns x P c.key.requests m j) else 1) *
      (if c.chunkRetained j then 1 else P1751.runsMass (P1751.IsHead c j.val)
        (actualChunkRuns x P c.key.requests m j.val).length (actualChunkRuns x P c.key.requests m j.val).sum) * chunkVal c x P m j *
      (if c.chunkRetained j then (if (P1751.npart c P m x).2.1 j = [] then 1 else 0) else
        P1751.runsLaw (P1751.IsHead c j.val) (actualChunkRuns x P c.key.requests m j.val).length
          (actualChunkRuns x P c.key.requests m j.val).sum ((P1751.npart c P m x).2.1 j)) := by
  unfold chunkVal
  by_cases h : c.chunkRetained j
  · simp only [P1751.npart, h, ite_true, true_and, mul_one]; rfl
  · simp only [P1751.npart, h, ite_false, false_and, one_mul, mul_one]
    exact (runs_weight _ (G.runs_pos' j)).symm

/-- One request. -/
theorem disk_split (q : Fin (rq c).length) :
    (if retainedTerminal c.key.requests q.val = true then diskMass (termDisk c x P m q) else 1) = termVal c x P m q *
      (if P1751.FreeTerminal c q.val then (((P1751.npart c P m x).2.2 q).map fun D =>
        S13.terminalAtomMass ((P1751.terminalAt c P m x q.val).map Sigma.fst) D).getD 0
        else if (P1751.npart c P m x).2.2 q = none then 1 else 0) := by
  unfold termVal
  by_cases hk : termKept c q.val
  · have h1 : retainedTerminal c.key.requests q.val = true := by
      obtain ⟨a, t, h⟩ := kept_terminal G.real hk
      unfold retainedTerminal; rw [h]
    have h2 : ¬ P1751.FreeTerminal c q.val := fun h => h.2 hk
    simp only [P1751.npart, h1, hk, h2, ite_true, ite_false, mul_one]
  · by_cases h1 : retainedTerminal c.key.requests q.val = true
    · have h2 : P1751.FreeTerminal c q.val := ⟨h1, hk⟩
      have h3 : ∃ a t, (rq c)[q.val]? = some (.terminal a t) := by
        unfold retainedTerminal at h1
        split at h1
        · rename_i a t h2; exact ⟨a, t, h2⟩
        · cases h1
      obtain ⟨a, t, h⟩ := h3
      simp only [P1751.npart, h1, hk, h2, ite_true, ite_false, one_mul, (G.rest_terminal h).2.2, Option.map_some, Option.getD_some]
      rfl
    · have h2 : ¬ P1751.FreeTerminal c q.val := fun h => h1 h.1
      simp only [P1751.npart, h1, hk, h2, ite_true, ite_false, one_mul, Bool.false_eq_true]

/-- **The weight of a whole chart is a product.** -/
theorem mass_split (hc : c.Separable) : chartMass P (chartCode c x P m) =
    P1751.keyPart c P m x * P1751.npMass c P m x (P1751.npart c P m x) := by
  have hw : (∏ b, P1300.blockWords ((rawChartKey c x P m).1 b)) * P1300.nuisanceWords (rawChartKey c x P m).2 =
      (∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) * (∏ j, chunkVal c x P m j) *
        ∏ i ∈ Finset.range (rq c).length, termVal c x P m i := env_words hc hc.2.2.1.2 G.real
  have h1 : ringMass P (centralRuns x) = ENNReal.ofReal (perimeterDensity P (palmBlue x)) * bias (centralRuns x) *
      ∏ j ∈ ringCentral c, gj c x P m j := by
    unfold ringMass
    rw [central_length, ← G.central_tiles.prod G.real S13.geometricRunMass]
    rfl
  have h2 : (∏ j ∈ ringCentral c, gj c x P m j) * ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), gj c x P m j =
      ∏ j, gj c x P m j := slices_split _
  have h3 := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin c.key.schema.chunks))) rfl fun j _ => G.slice_split j
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, G.head_prod, G.kept_bias hc] at h3
  have h4 := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin c.key.schema.sweeps))) rfl fun i _ => G.sweep_split i
  rw [Finset.prod_mul_distrib] at h4
  have h5 := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin (rq c).length))) rfl fun q _ => G.disk_split q
  rw [Finset.prod_mul_distrib] at h5
  unfold chartMass P1751.keyPart P1751.npMass
  rw [hw, G.all_callers, show (chartCode c x P m).1 = centralRuns x from rfl, h1, h4, ← Fin.prod_univ_eq_prod_range
    (fun q => if retainedTerminal c.key.requests q = true then diskMass (termDisk c x P m q) else 1), h5,
    ← Fin.prod_univ_eq_prod_range (fun i => sweepVal c x P m i), ← Fin.prod_univ_eq_prod_range (fun q => termVal c x P m q)]
  set F := ((chartCode c x P m).2.map fun q => (q.map P1751.frameMass).getD 1).prod
  set D := ENNReal.ofReal (perimeterDensity P (palmBlue x))
  set S₁ := ∏ i : Fin c.key.schema.sweeps, sweepVal c x P m i
  set T₁ := ∏ q : Fin (rq c).length, termVal c x P m q
  set J := ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), gj c x P m j
  calc _ = D * F * S₁ * T₁ * (bias (centralRuns x) * ((∏ j ∈ ringCentral c, gj c x P m j) * J)) * _ * _ := by
        rw [show ∀ a b : ℝ≥0∞, D * F * S₁ * T₁ * (bias (centralRuns x) * ((∏ j ∈ ringCentral c, gj c x P m j) * J)) * a * b =
          D * bias (centralRuns x) * (∏ j ∈ ringCentral c, gj c x P m j) * (F * (S₁ * a) * J * (T₁ * b)) from fun a b => by ring]
    _ = _ := by rw [h2, h3]; ring

end St
end CriticalFK.P1921

open CriticalFK CriticalFK.P1921 in
/-- **`H22.Gap2`.** Key, hidden data and nuisance data are coordinates of a class of whole charts, and its weight is a product. -/
theorem CriticalFK.P1921.Gap2_of : CriticalFK.H22.Gap2 := by
  intro c hc P _ m x hx
  have Gx := st_of hx.1
  refine ⟨?_, fun y hy => ?_⟩
  · unfold H22.fullMass
    rw [Gx.mass_split hc]; ring
  have Gy := st_of hy.1
  refine ⟨⟨fun ⟨h1, h2, h3⟩ => ?_, fun h => ?_⟩, fun h1 h2 => ?_⟩
  · exact Near.full_eq ⟨Gy, Gx, h1, h2⟩ h3
  · have F : Full c P m y x := ⟨Gy, Gx, h⟩
    exact ⟨F.key_eq, F.hidden_eq, F.npart_eq⟩
  · have N : Near c P m y x := ⟨Gy, Gx, h1, h2⟩
    exact ⟨N.keyPart_eq, funext N.npMass_eq⟩

#print axioms CriticalFK.P1921.Gap2_of
