import CriticalFK.P657Plan
import CriticalFK.P223Product
import MoT.S06P8D

/-! P841: the tag/array construction and a finite proof outline. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P841

abbrev Tags (r : ℕ) := ℕ → Fin (r+1)
abbrev Array (n r : ℕ) := ℕ → Fin (r+1) → Fin (n+1)
abbrev Lists (n r : ℕ) := Fin (r+1) → ℕ → Fin (n+1)

def tags {n r} (tag : Fin (n+1) → Fin (r+1)) (u : ℕ → Fin (n+1)) : Tags r :=
  fun j => tag (u j)

def sample {n r} (p : Tags r × Array n r) : ℕ → Fin (n+1) :=
  fun j => p.2 j (p.1 j)

def extract {n r} (t : Tags r) (v : Array n r) : Lists n r :=
  fun b m => v (Nat.nth (fun j => t j = b) m) b

def recurrent {r} (t : Tags r) : Prop := ∀ b, {j | t j = b}.Infinite

def classLaw {n r} (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1))
    (b : Fin (r+1)) : Measure (Fin (n+1)) := cond μ {a | tag a = b}

def tagLaw {n r} (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1)) :=
  Measure.infinitePi fun _ : ℕ => μ.map tag

def arrayLaw {n r} (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1)) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi (classLaw μ tag)

def listLaw {n r} (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1)) :=
  Measure.infinitePi fun b => Measure.infinitePi fun _ : ℕ => classLaw μ tag b

theorem tags_measurable {n r} (tag : Fin (n+1) → Fin (r+1)) :
    Measurable (tags tag) := by
  exact measurable_pi_iff.2 fun j => (measurable_of_finite tag).comp (measurable_pi_apply j)

theorem measurable_get {ι A : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace A] :
    Measurable (fun p : (ι → A) × ι => p.1 p.2) :=
  measurable_from_prod_countable_left fun j => measurable_pi_apply j

theorem sample_measurable {n r} : Measurable (@sample n r) := by
  refine measurable_pi_iff.2 fun j => ?_
  change Measurable (fun p : Tags r × Array n r => p.2 j (p.1 j))
  have ha : Measurable (fun p : Tags r × Array n r => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hb : Measurable (fun p : Tags r × Array n r => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  exact measurable_get.comp (ha.prodMk hb)

theorem extract_measurable {n r} :
    Measurable (fun p : Tags r × Array n r => extract p.1 p.2) := by
  refine measurable_pi_iff.2 fun b => measurable_pi_iff.2 fun m => ?_
  have hn : Measurable (fun p : Tags r × Array n r => Nat.nth (fun j => p.1 j = b) m) :=
    MoT.S06P8.measurable_nth (fun j => by measurability) m
  exact (measurable_pi_apply b).comp (measurable_get.comp (measurable_snd.prodMk hn))

theorem thin_measurable {n r} (tag : Fin (n+1) → Fin (r+1)) :
    Measurable (P657.thin tag) := by
  refine measurable_pi_iff.2 fun b => measurable_pi_iff.2 fun m => ?_
  have hn : Measurable (fun u : ℕ → Fin (n+1) => Nat.nth (fun j => tag (u j) = b) m) :=
    MoT.S06P8.measurable_nth (fun j => ((measurable_of_finite tag).comp
      (measurable_pi_apply j)) (measurableSet_singleton b)) m
  exact measurable_get.comp (measurable_id.prodMk hn)

/-- Assembly from three independent law identities: sampling, extraction, and
compatibility. Subsequent files establish these without hypotheses. -/
theorem Gap4_from
    (hs : ∀ n r (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1)),
      IsProbabilityMeasure μ → (∀ b, μ {a | tag a = b} ≠ 0) →
      ((tagLaw μ tag).prod (arrayLaw μ tag)).map sample =
        Measure.infinitePi fun _ : ℕ => μ)
    (he : ∀ n r (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1)),
      IsProbabilityMeasure μ → (∀ b, μ {a | tag a = b} ≠ 0) →
      ((tagLaw μ tag).prod (arrayLaw μ tag)).map (fun p => (p.1,extract p.1 p.2)) =
        (tagLaw μ tag).prod (listLaw μ tag))
    (hc : ∀ n r (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1)),
      IsProbabilityMeasure μ → (∀ b, μ {a | tag a = b} ≠ 0) →
      ∀ᵐ p ∂(tagLaw μ tag).prod (arrayLaw μ tag),
        (tags tag (sample p),P657.thin tag (sample p)) = (p.1,extract p.1 p.2)) :
    P657.Gap4 := by
  intro n r μ tag hμ hp
  refine ⟨thin_measurable tag, ?_⟩
  have ht : (Measure.infinitePi fun _ : ℕ => μ).map (tags tag) = tagLaw μ tag := by
    letI := hμ
    exact Measure.infinitePi_map_pi _ (fun _ => measurable_of_finite tag)
  change (Measure.infinitePi fun _ : ℕ => μ).map
    (fun u => (tags tag u, P657.thin tag u)) =
      ((Measure.infinitePi fun _ : ℕ => μ).map (tags tag)).prod (listLaw μ tag)
  rw [ht]
  conv_lhs => rw [← hs n r μ tag hμ hp]
  rw [Measure.map_map ((tags_measurable tag).prodMk (thin_measurable tag))
    sample_measurable]
  exact (Measure.map_congr (hc n r μ tag hμ hp)).trans (he n r μ tag hμ hp)

end CriticalFK.P841

#print axioms CriticalFK.P841.Gap4_from
#print axioms MoT.S06P8.measurable_nth
#print axioms CriticalFK.P223.infinitePi_zip
