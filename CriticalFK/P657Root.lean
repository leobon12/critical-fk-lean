import CriticalFK.S48StatementsFan
import CriticalFK.P480Tape
import CriticalFK.P480Run
import CriticalFK.P481Cap

/-! P657: the complete list and source number at the root. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P657
open I01 S48

theorem seed_probability : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
theorem seeds_probability : IsProbabilityMeasure seedsLaw := by
  letI := seed_probability
  unfold seedsLaw
  infer_instance

def numbersAt (key : List ℕ) (u : Seeds) : ℝ × (ℕ → ℝ) :=
  (sourceSeed u key, targetSeed u key)

theorem numbersAt_measurable (key : List ℕ) : Measurable (numbersAt key) :=
  (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem numbersAt_law (key : List ℕ) :
    seedsLaw.map (numbersAt key) =
      seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw) := by
  letI := seed_probability
  let f : Option ℕ → SeedKey := fun o => o.elim (1,key,0) (fun j => (2,key,j))
  have hf : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · have := congrArg (fun p : SeedKey => p.1.val) h
      norm_num [f] at this
    · have := congrArg (fun p : SeedKey => p.1.val) h
      norm_num [f] at this
    · have := congrArg (fun p : SeedKey => p.2.2) h
      simpa [f] using this
  have h := P348.infinitePi_reindex seedLaw hf
  have hm : Measurable (fun u : Seeds => fun o => u (f o)) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hs : Measurable (fun u : Option ℕ → ℝ => (u none, fun j => u (some j))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  calc
    _ = ((seedsLaw.map (fun u o => u (f o))).map
        (fun u : Option ℕ → ℝ => (u none, fun j => u (some j)))) :=
      (Measure.map_map hs hm).symm
    _ = _ := by rw [seedsLaw,h]; exact P480.split_none seedLaw

theorem rootNumbers_measurable : Measurable rootNumbers := by
  apply measurable_from_prod_countable_right
  intro D
  cases h : joinedDisk D.2 with
  | none => simpa only [rootNumbers,h] using
      (measurable_const : Measurable (fun _ : Seeds => ((0 : ℝ),fun _ : ℕ => (0 : ℝ))))
  | some J =>
    simp only [rootNumbers,h]
    exact numbersAt_measurable J.interior.key

theorem rootNumbers_fibre {p : ℕ} (hp : 0 < p) (D : S03.Disk p) :
    seedsLaw.map (fun u => rootNumbers (⟨p,D⟩,u)) =
      seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw) := by
  obtain ⟨J,hJ,-⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨p,D⟩ hp).1
  simp only [rootNumbers,hJ]
  exact numbersAt_law J.interior.key

theorem rootNumbers_law {k : ℕ} (hk : 0 < k) :
    (fanLaw k).map rootNumbers =
      seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw) := by
  letI := seeds_probability
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply rootNumbers_measurable hA,fanLaw,
    Measure.prod_apply (rootNumbers_measurable hA)]
  rw [lintegral_map (measurable_measure_prodMk_left (rootNumbers_measurable hA))
    (measurable_of_countable _)]
  have hf (D : S03.Disk k) :
      seedsLaw {u | rootNumbers (⟨k,D⟩,u) ∈ A} =
        (seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw)) A := by
    have hm : Measurable (fun u : Seeds => rootNumbers (⟨k,D⟩,u)) :=
      rootNumbers_measurable.comp (measurable_const.prodMk measurable_id)
    rw [← rootNumbers_fibre hk D,Measure.map_apply hm hA]
    rfl
  change (∫⁻ D : S03.Disk k, seedsLaw {u | rootNumbers (⟨k,D⟩,u) ∈ A}
    ∂S03.criticalDisk k) = _
  simp_rw [hf]
  simp

end CriticalFK.P657

#print axioms CriticalFK.P657.rootNumbers_law
