import CriticalFK.P1815Draw

/-! P1815, part 6: **reading**: lists and points in all levels of a window are functions of the lengths there and of the seeds (`tread_eq`, `pread_eq`); and blocks seen through a
measurable map (`TBlock.pull`, `SBlock.pull`): the blocks of a shell are those of the prototype. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815

variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S] (e₀ : S)

section Read
variable {B : ℕ → Set S} (T : ∀ k, TBlock e₀ (prev B k)) (P : ∀ k, SBlock e₀ (prev B k))

/-- The list in level k from the lengths π k and the seeds s k. -/
def tread (π : ℕ → Measure S) (s : ℕ → ℝ) : ℕ → Lst S
  | 0 => if π 0 univ = 0 then fun _ => (false,e₀) else (T 0).F ((π 0,fun _ => (false,e₀)),s 0)
  | k + 1 => if π (k + 1) univ = 0 then fun _ => (false,e₀) else (T (k + 1)).F ((π (k + 1),tread π s k),s (k + 1))

/-- The point, if it is in level k. -/
def pread (π : ℕ → Measure S) (s : ℕ → ℝ) : ℕ → S
  | 0 => ((P 0).F (π 0,s 0)).2
  | k + 1 => if ((P (k + 1)).F (π (k + 1),s (k + 1))).1 then ((P (k + 1)).F (π (k + 1),s (k + 1))).2 else pread π s k

theorem sub_empty (l : Lst S) : sub e₀ ∅ l = fun _ => (false,e₀) := by
  funext k
  rcases sub_cases e₀ (B := ∅) l k with h | h
  · exact h
  · obtain ⟨i,-,h2,-⟩ := (sub_spec e₀ h).1 rfl
    exact absurd h2.2 (notMem_empty _)

theorem sub_none {D : Set S} {l : Lst S} (h : ∀ i, l i ∉ tg D) : sub e₀ D l = fun _ => (false,e₀) := by
  funext k
  rcases sub_cases e₀ (B := D) l k with h' | h'
  · exact h'
  · obtain ⟨i,-,h2,-⟩ := (sub_spec e₀ h').1 rfl
    exact absurd h2 (h i)

/-- The seeds up to level K suffice. -/
theorem tread_eq {π : ℕ → Measure S} {s : ℕ → ℝ} {l : Lst S} {K : ℕ} (h0 : ∀ k ≤ K, π k univ = 0 → ∀ i, l i ∉ tg (B k))
    (h1 : ∀ k ≤ K, π k univ ≠ 0 → (T k).F ((π k,sub e₀ (prev B k) l),s k) = sub e₀ (B k) l) : tread e₀ T π s K = sub e₀ (B K) l := by
  induction K with
  | zero =>
    unfold tread
    split_ifs with h
    · exact (sub_none e₀ (h0 0 le_rfl h)).symm
    · have := h1 0 le_rfl h
      have e : sub e₀ (prev B 0) l = fun _ => (false,e₀) := sub_empty e₀ l
      rw [e] at this
      exact this
  | succ K ih =>
    unfold tread
    split_ifs with h
    · exact (sub_none e₀ (h0 _ le_rfl h)).symm
    · rw [ih (fun k hk => h0 k (hk.trans (Nat.le_succ K))) fun k hk => h1 k (hk.trans (Nat.le_succ K))]
      exact h1 _ le_rfl h

theorem pread_eq {π : ℕ → Measure S} {s : ℕ → ℝ} {x : S} {K : ℕ} (h1 : ∀ k ≤ K, x ∈ B k → (P k).F (π k,s k) = shell e₀ (prev B k) x) (hx : x ∈ B K) :
    pread e₀ P π s K = x := by
  induction K with
  | zero =>
    unfold pread
    rw [h1 0 le_rfl hx]
    unfold shell; rw [ite_eq_right (show x ∉ prev B 0 from notMem_empty x)]
  | succ K ih =>
    unfold pread
    rw [h1 _ le_rfl hx]
    unfold shell
    by_cases h : x ∈ B K
    · rw [ite_eq_left (show x ∈ prev B (K + 1) from h)]
      simp only [Bool.false_eq_true, ite_false]
      exact ih (fun k hk => h1 k (hk.trans (Nat.le_succ K))) h
    · rw [ite_eq_right (show x ∉ prev B (K + 1) from h)]
      simp

end Read

/-! ### Almost sure readings -/

section Ae
variable {I : Type} {A : I → ℕ → Set S} (G : Grid A) (T : ∀ i k, TBlock e₀ (prev (A i) k)) (P : ∀ i k, SBlock e₀ (prev (A i) k))
include G

theorem list_read {ν : Measure S} [IsFiniteMeasure ν] {i : I} {k : ℕ} (h : ν (A i k) ≠ 0) : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => nrm e₀ ν),
    ∀ᵐ s ∂tlaw e₀ T ν i k (code x), (T i k).F ((ν.restrict (A i k),sub e₀ (prev (A i) k) (code x)),s) = sub e₀ (A i k) (code x) := by
  obtain ⟨n1,n2⟩ := nrm_cond e₀ h
  have mB := G.meas i k
  have m1 : Measurable fun x : ℕ → S => (mask e₀ (A i k) (code x),sub e₀ (A i k) (code x)) := ((mask_meas e₀ mB).comp code_meas).prodMk ((sub_meas e₀ mB).comp code_meas)
  have h1 := congrArg (Measure.map Prod.snd) (split_law e₀ (nrm e₀ ν) mB n2)
  have i1 : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => nrm e₀ ν).map fun x => mask e₀ (A i k) (code x)) :=
    (Measure.isProbabilityMeasure_map_iff m1.fst.aemeasurable).2 inferInstance
  have e2 : listLaw (nrm e₀ ν) (A i k) = lists e₀ (ν.restrict (A i k)) := by unfold listLaw lists; rw [n1]
  rw [e2, Measure.map_map measurable_snd m1, Measure.map_snd_prod, measure_univ, one_smul] at h1
  have h2 := (T i k).read (ν.restrict (A i k))
  rw [← h1] at h2
  have h3 := ae_of_ae_map (measurable_snd.comp m1).aemeasurable h2
  filter_upwards [h3] with x hx
  have e3 := sub_sub e₀ (G.prev_sub i k) (code x)
  dsimp only [Function.comp_apply] at hx
  rw [e3] at hx
  exact hx

theorem list_off {ν : Measure S} [IsFiniteMeasure ν] (h0 : ν univ ≠ 0) {i : I} {k : ℕ} (h : ν (A i k) = 0) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => nrm e₀ ν), ∀ j, x j ∉ A i k := ae_all_iff.2 fun j => by
  have e1 : nrm e₀ ν = (ν univ)⁻¹ • ν := ite_eq_left ⟨pos_iff_ne_zero.2 h0,(measure_ne_top ν univ).lt_top⟩
  have h1 : nrm e₀ ν (A i k) = 0 := by rw [e1, Measure.smul_apply, h, smul_zero]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => nrm e₀ ν) j).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h1)

theorem point_read {ν : Measure S} [IsFiniteMeasure ν] (h0 : ν univ ≠ 0) (i : I) (k : ℕ) : ∀ᵐ x ∂nrm e₀ ν, x ∈ A i k → ν (A i k) ≠ 0 ∧
    ∀ᵐ s ∂plaw e₀ P ν i k x, (P i k).F (ν.restrict (A i k),s) = shell e₀ (prev (A i) k) x := by
  by_cases h : ν (A i k) = 0
  · have e1 : nrm e₀ ν = (ν univ)⁻¹ • ν := ite_eq_left ⟨pos_iff_ne_zero.2 h0,(measure_ne_top ν univ).lt_top⟩
    have h1 : nrm e₀ ν (A i k) = 0 := by rw [e1, Measure.smul_apply, h, smul_zero]
    exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun x hx hx' => absurd hx' hx
  · obtain ⟨n1,n2⟩ := nrm_cond e₀ h
    have h1 := (P i k).read (ν.restrict (A i k))
    rw [← n1] at h1
    have h2 : (nrm e₀ ν).restrict (A i k) ≪ (nrm e₀ ν)[|A i k] := by
      unfold ProbabilityTheory.cond
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    have h3 := (ae_restrict_iff' (G.meas i k)).1 (h2.ae_le h1)
    filter_upwards [h3] with x hx hxA
    refine ⟨h,?_⟩
    unfold plaw
    rw [ite_eq_left hxA]
    exact hx hxA

end Ae

/-! ### Blocks through a map -/

section Pull
variable (τ : S ≃ᵐ S) (hτ : τ e₀ = e₀)

def push (τ : S → S) (l : Lst S) : Lst S := fun i => ((l i).1,τ (l i).2)

theorem push_meas {τ : S → S} (h : Measurable τ) : Measurable (push τ) :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).fst).prodMk (h.comp (measurable_pi_apply i).snd)

include hτ

theorem sub_push {D : Set S} (l : Lst S) : sub e₀ D (push τ l) = push τ (sub e₀ (τ ⁻¹' D) l) := by
  have hm : ∀ i, push τ l i ∈ tg D ↔ l i ∈ tg (τ ⁻¹' D) := fun i => Iff.rfl
  have hc : ∀ i, Nat.count (fun j => push τ l j ∈ tg D) i = Nat.count (fun j => l j ∈ tg (τ ⁻¹' D)) i := fun i => rfl
  funext k
  rcases sub_cases e₀ (B := τ ⁻¹' D) l k with h | h
  · rcases sub_cases e₀ (B := D) (push τ l) k with h' | h'
    · rw [h']; unfold push; rw [h]; simp only [hτ]
    · obtain ⟨i,-,h2,h3⟩ := (sub_spec e₀ h').1 rfl
      have h4 : sub e₀ (τ ⁻¹' D) l k = l i := (sub_spec e₀ ((hm i).1 h2).1).2 ⟨i,rfl,h2,h3⟩
      rw [h] at h4
      have h5 : (l i).1 = true := h2.1
      rw [← h4] at h5; exact absurd h5 (by simp)
  · obtain ⟨i,h1,h2,h3⟩ := (sub_spec e₀ h).1 rfl
    refine (sub_spec e₀ (show (push τ (sub e₀ (τ ⁻¹' D) l) k).1 = true from h)).2 ⟨i,?_,h2,h3⟩
    unfold push; rw [h1]

theorem nrm_push (π : Measure S) : nrm e₀ (π.map τ) = (nrm e₀ π).map τ := by
  have hu : π.map τ univ = π univ := by rw [Measure.map_apply τ.measurable MeasurableSet.univ, preimage_univ]
  unfold nrm S11.seedLaw S11.lengthSampling
  rw [hu]
  split_ifs
  · rw [Measure.map_smul _ τ.measurable.aemeasurable]
  · rw [Measure.map_dirac' τ.measurable, hτ]

theorem lists_push (π : Measure S) : lists e₀ (π.map τ) = (lists e₀ π).map (push τ) := by
  unfold lists
  rw [Measure.map_map (push_meas τ.measurable) code_meas, nrm_push e₀ τ hτ]
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => nrm e₀ π) (f := fun _ => τ) fun _ => τ.measurable
  have m : Measurable fun (x : ℕ → S) (i : ℕ) => τ (x i) := measurable_pi_iff.2 fun i => τ.measurable.comp (measurable_pi_apply i)
  rw [← h, Measure.map_map code_meas m]
  rfl

def TBlock.pull {D D' : Set S} (mD : MeasurableSet D') (hD : τ ⁻¹' D' = D) (T : TBlock e₀ D') : TBlock e₀ D where
  H := T.H.comap (fun r => ((r.1.1.map τ,push τ r.1.2),push τ r.2))
    ((((Measure.measurable_map _ τ.measurable).comp measurable_fst.fst).prodMk ((push_meas τ.measurable).comp measurable_fst.snd)).prodMk ((push_meas τ.measurable).comp measurable_snd))
  F := fun r => push τ.symm (T.F ((r.1.1.map τ,push τ r.1.2),r.2))
  markov := by have := T.markov; infer_instance
  meas := (push_meas τ.symm.measurable).comp (T.meas.comp ((((Measure.measurable_map _ τ.measurable).comp measurable_fst.fst).prodMk ((push_meas τ.measurable).comp measurable_fst.snd)).prodMk measurable_snd))
  free := fun π g hg C hC => by
    subst hD
    have hs : ∀ l, push τ.symm (push τ l) = l := fun l => by funext i; unfold push; simp
    have h := T.free (π.map τ) (fun l => g (push τ.symm l)) (hg.comp (push_meas τ.symm.measurable)) C hC
    have m1 : Measurable fun l => g (push τ.symm (sub e₀ D' l)) := (hg.comp (push_meas τ.symm.measurable)).comp (sub_meas e₀ mD)
    have m2 : Measurable fun l => g (push τ.symm (sub e₀ D' l)) * T.H ((π.map τ,sub e₀ D' l),l) C :=
        m1.mul ((T.H.measurable_coe hC).comp ((measurable_const.prodMk (sub_meas e₀ mD)).prodMk measurable_id))
    rw [lists_push e₀ τ hτ, lintegral_map m1 (push_meas τ.measurable), lintegral_map m2 (push_meas τ.measurable)] at h
    simp only [sub_push e₀ τ hτ, hs] at h
    simpa only [Kernel.comap_apply] using h
  read := fun π => by
    subst hD
    have hs : ∀ l, push τ.symm (push τ l) = l := fun l => by funext i; unfold push; simp
    have h := T.read (π.map τ)
    rw [lists_push e₀ τ hτ] at h
    filter_upwards [ae_of_ae_map (push_meas τ.measurable).aemeasurable h] with l hl
    rw [Kernel.comap_apply]
    rw [sub_push e₀ τ hτ] at hl
    filter_upwards [hl] with s hs'
    rw [hs', hs]

def SBlock.pull {D D' : Set S} (_ : MeasurableSet D') (hD : τ ⁻¹' D' = D) (P : SBlock e₀ D') : SBlock e₀ D where
  H := P.H.comap (fun r => (r.1.map τ,τ r.2)) (((Measure.measurable_map _ τ.measurable).comp measurable_fst).prodMk (τ.measurable.comp measurable_snd))
  F := fun r => ((P.F (r.1.map τ,r.2)).1,τ.symm (P.F (r.1.map τ,r.2)).2)
  markov := by have := P.markov; infer_instance
  meas := by
    have m : Measurable fun r : Measure S × ℝ => P.F (r.1.map τ,r.2) := P.meas.comp (((Measure.measurable_map _ τ.measurable).comp measurable_fst).prodMk measurable_snd)
    exact m.fst.prodMk (τ.symm.measurable.comp m.snd)
  free := fun π C hC => by
    have h := P.free (π.map τ) C hC
    have m : Measurable fun x => P.H (π.map τ,x) C := (P.H.measurable_coe hC).comp measurable_prodMk_left
    rw [nrm_push e₀ τ hτ, lintegral_map m τ.measurable] at h
    simpa only [Kernel.comap_apply] using h
  read := fun π => by
    subst hD
    have h := P.read (π.map τ)
    rw [nrm_push e₀ τ hτ] at h
    filter_upwards [ae_of_ae_map τ.measurable.aemeasurable h] with x hx
    rw [Kernel.comap_apply]
    filter_upwards [hx] with s hs
    rw [hs]
    unfold shell
    by_cases h : τ x ∈ D'
    · rw [ite_eq_left h, ite_eq_left (show x ∈ τ ⁻¹' D' from h)]
      exact Prod.ext rfl (τ.symm_apply_eq.2 hτ.symm)
    · rw [ite_eq_right h, ite_eq_right (show x ∉ τ ⁻¹' D' from h)]
      exact Prod.ext rfl (by simp)
  flat := fun π x hx y hy => by
    subst hD
    rw [Kernel.comap_apply, Kernel.comap_apply]
    exact P.flat _ _ hx _ hy

end Pull

end CriticalFK.P1815
