import CriticalFK.P1548Shared
import CriticalFK.P2068Density
import CriticalFK.P1548Parts

/-! P1548: the measure theory of the assembly. `affine_marks`: let Bad be a null set of marks (seeds and ranks) of one input. For almost all seeds s of the other input: if the marks w₀ in the finite set K are the
images of those of s under affine maps from a countable set, then fresh seeds outside of K do not lead into Bad. `time_affine`: marks of requests are such images. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1548
open I01
open P1995 (mix)
open P2068 (onMarks glue cubeLaw)

theorem glue_bad (K : Finset ℕ) {Bad : Set MosaicMarks} (hB : mosaicMarkLaw Bad = 0) (l : List ℕ) : ∀ᵐ v ∂cubeLaw K, ∀ᵐ w ∂seedsLaw, (glue K v w,l) ∉ Bad := by
  have h := P2068.marks_ae.1 (measure_eq_zero_iff_ae_notMem.1 hB) l
  have h1 : ∀ᵐ p ∂(cubeLaw K).prod seedsLaw, (glue K p.1 p.2,l) ∉ Bad :=
    ae_of_ae_map (p := fun s => (s,l) ∉ Bad) (P2068.glue_measurable K).aemeasurable (by rw [P2068.glue_law]; exact h)
  exact Measure.ae_ae_of_ae_prod h1

/-- **Affine images of the marks avoid a null set.** -/
theorem affine_marks {Bad : Set MosaicMarks} (hB : mosaicMarkLaw Bad = 0) {C : Set (ℝ × ℝ)} (hC : C.Countable) (h0 : ∀ c ∈ C, c.1 ≠ 0) :
    ∀ᵐ s ∂seedsLaw, ∀ (K : Finset ℕ) (l : List ℕ) (w₀ : Seeds), (∀ key, w₀ key ∈ Ioo (0 : ℝ) 1) → (∀ k ∈ K, ∃ c ∈ C, w₀ (4,[],k) = c.1 * s (4,[],k) + c.2) →
      ∀ᵐ w ∂seedsLaw, (mix (K : Set ℕ) w₀ w,l) ∉ Bad := by
  have := hC.to_subtype
  have h : ∀ᵐ s ∂seedsLaw, ∀ (K : Finset ℕ) (l : List ℕ) (n : K → C), (∀ k, (n k).1.1 * onMarks K s k + (n k).1.2 ∈ Ioo (0 : ℝ) 1) →
      ∀ᵐ w ∂seedsLaw, (glue K (fun k => (n k).1.1 * onMarks K s k + (n k).1.2) w,l) ∉ Bad := by
    refine ae_all_iff.2 fun K => ae_all_iff.2 fun l => ae_all_iff.2 fun n => ?_
    have h1 := P2068.affine_null K (S := {v | ¬ ∀ᵐ w ∂seedsLaw, (glue K v w,l) ∉ Bad}) (glue_bad K hB l) (fun k => (n k).1.1) (fun k => (n k).1.2) fun k => h0 _ (n k).2
    rw [← P2068.onMarks_law K] at h1
    filter_upwards [ae_of_ae_map (P2068.onMarks_measurable K).aemeasurable h1] with s hs h2 using not_not.1 (hs h2)
  filter_upwards [h] with s hs K l w₀ h1 h2
  choose c hc e using fun k : K => h2 k k.2
  have e' : (fun k : K => ((⟨c k,hc k⟩ : C) : ℝ × ℝ).1 * onMarks K s k + ((⟨c k,hc k⟩ : C) : ℝ × ℝ).2) = onMarks K w₀ := funext fun k => (e k).symm
  have h3 := hs K l (fun k => ⟨c k,hc k⟩) fun k => by have h4 := h1 (4,[],(k : ℕ)); rw [e k] at h4; exact h4
  rw [e'] at h3
  filter_upwards [h3] with w hw
  rwa [P2068.mix_glue]

/-- Affine maps between bands. -/
def bandMaps (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : (ℝ × ℝ) × (ℚ × ℚ) × (ℚ × ℚ) => (p.1.1 * ((p.2.1.2 : ℝ) - p.2.1.1) / ((p.2.2.2 : ℝ) - p.2.2.1),(p.1.1 * p.2.1.1 + p.1.2 - p.2.2.1) / ((p.2.2.2 : ℝ) - p.2.2.1))) ''
    ((C ×ˢ univ) ∩ {p | p.1.1 ≠ 0 ∧ p.2.1.1 < p.2.1.2 ∧ p.2.2.1 < p.2.2.2})

theorem bandMaps_countable {C : Set (ℝ × ℝ)} (hC : C.Countable) : (bandMaps C).Countable := ((hC.prod countable_univ).mono inter_subset_left).image _

theorem bandMaps_slope {C : Set (ℝ × ℝ)} : ∀ c ∈ bandMaps C, c.1 ≠ 0 := by
  rintro _ ⟨⟨c,⟨a,b⟩,⟨a',b'⟩⟩,⟨-,h1,h2,h3⟩,rfl⟩
  have h2' : (a : ℝ) < b := by exact_mod_cast h2
  have h3' : (a' : ℝ) < b' := by exact_mod_cast h3
  exact div_ne_zero (mul_ne_zero h1 (sub_pos.2 h2').ne') (sub_pos.2 h3').ne'

/-- Two marks whose times are related by c. -/
theorem time_affine {C : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hc : c ∈ C) (h0 : c.1 ≠ 0) {u u' : MosaicMarks} {lo hi lo' hi' : ℚ} {k : ℕ} (h1 : lo < hi) (h2 : lo' < hi')
    (h : mosaicTime u' (.mark lo' hi' k) = c.1 * mosaicTime u (.mark lo hi k) + c.2) : ∃ d ∈ bandMaps C, u'.1 (4,[],k) = d.1 * u.1 (4,[],k) + d.2 := by
  refine ⟨_,⟨(c,(lo,hi),(lo',hi')),⟨⟨hc,mem_univ _⟩,h0,h1,h2⟩,rfl⟩,?_⟩
  have h2' : (lo' : ℝ) < hi' := by exact_mod_cast h2
  have h3 : (hi' : ℝ) - lo' ≠ 0 := (sub_pos.2 h2').ne'
  simp only [mosaicTime] at h
  field_simp
  linear_combination h

/-- A request which asks for a part with the mark number k contains this mark. -/
theorem reads_mark {v : I01.SurfaceInput} {q : MosaicRequests} {m : MosaicMarks} {n : ℕ} {P : Part} (h : Reads v q m n P) {k : ℕ} {a : ℕ × S12.Address} {φ : ℝ} (hk : P.Uses k a φ) :
    ∃ lo hi : ℚ, lo < hi ∧ mosaicTime m (.mark lo hi k) = φ := by
  have cut : ∀ t e, ReadsCut m t e → e = .mark k φ → ∃ lo hi : ℚ, lo < hi ∧ mosaicTime m (.mark lo hi k) = φ := by
    rintro t _ h rfl
    cases t <;> simp only [ReadsCut] at h
    obtain ⟨rfl,h1,h2⟩ := h; exact ⟨_,_,h1,h2⟩
  have frm : ∀ A b t e (τ : ℝ≥0), ReadsFrom v q m A b t e → e = .mark k τ → ∃ lo hi : ℚ, lo < hi ∧ mosaicTime m (.mark lo hi k) = τ := by
    rintro A b t _ τ h rfl
    cases t <;> simp only [ReadsFrom] at h
    obtain ⟨rfl,h1,h2⟩ := h; exact ⟨_,_,h1,h2⟩
  have til : ∀ A b t e (τ : ℝ≥0), ReadsTo v q m A b t e → e = .mark k τ → ∃ lo hi : ℚ, lo < hi ∧ mosaicTime m (.mark lo hi k) = τ := by
    rintro A b t _ τ h rfl
    cases t <;> simp only [ReadsTo] at h
    obtain ⟨rfl,h1,h2⟩ := h; exact ⟨_,_,h1,h2⟩
  cases P with
  | sweep a e f =>
    obtain ⟨A,t,t',-,-,h1,h2⟩ := h
    obtain ⟨τ,h3 | h3,-,rfl⟩ := hk
    · exact frm _ _ _ _ _ h1 h3
    · exact til _ _ _ _ _ h2 h3
  | rest a e => obtain ⟨A,t,-,-,h1⟩ := h; obtain ⟨τ,h3,-,rfl⟩ := hk; exact frm _ _ _ _ _ h1 h3
  | bridge a i => exact hk.elim
  | slice a i e f =>
    obtain ⟨A,ε,t,t',-,-,-,h1,h2⟩ := h
    obtain ⟨h3 | h3,-⟩ := hk
    · exact cut _ _ h1 h3
    · exact cut _ _ h2 h3
  | central e f =>
    obtain ⟨t,t',-,h1,h2⟩ := h
    obtain ⟨h3 | h3,-⟩ := hk
    · exact cut _ _ h1 h3
    · exact cut _ _ h2 h3

theorem reads_tag {v : I01.SurfaceInput} {h : ℕ} {m : MosaicMarks} {J : List ℕ} {π : List Part} (hr : ReadsAll v h m J π) {P : Part} (hP : P ∈ π) {k : ℕ} {a : ℕ × S12.Address} {φ : ℝ}
    (hk : P.Uses k a φ) : ∃ lo hi : ℚ, lo < hi ∧ mosaicTime m (.mark lo hi k) = φ := by
  obtain ⟨n,hn⟩ : ∃ n, Reads v (mosaicRequests h) m n P := by
    unfold ReadsAll at hr
    induction hr with
    | nil => cases hP
    | cons h1 _ ih => rcases List.mem_cons.1 hP with rfl | hP
                      · exact ⟨_,h1⟩
                      · exact ih hP
  exact reads_mark hn hk

/-- Only finitely many marks occur. -/
theorem tags_finite (π : List Part) : (tags π).Finite := by
  have cut : ∀ e : Cut, {k | ∃ φ, e = .mark k φ}.Finite := fun e => by
    cases e with
    | mark k φ => exact (finite_singleton k).subset fun k' ⟨φ',h⟩ => by cases h; rfl
    | _ => exact finite_empty.subset fun k' ⟨φ',h⟩ => by cases h
  have stp : ∀ e : Stop, {k | ∃ τ, e = .mark k τ}.Finite := fun e => by
    cases e with
    | mark k φ => exact (finite_singleton k).subset fun k' ⟨φ',h⟩ => by cases h; rfl
    | _ => exact finite_empty.subset fun k' ⟨φ',h⟩ => by cases h
  have one : ∀ P : Part, {k | ∃ x φ, P.Uses k x φ}.Finite := fun P => by
    cases P with
    | sweep a e f => refine ((stp e).union (stp f)).subset ?_; rintro k ⟨x,φ,τ,h | h,-⟩; exacts [.inl ⟨τ,h⟩,.inr ⟨τ,h⟩]
    | rest a e => refine (stp e).subset ?_; rintro k ⟨x,φ,τ,h,-⟩; exact ⟨τ,h⟩
    | bridge a i => exact finite_empty.subset fun k ⟨x,φ,h⟩ => h
    | slice a i e f => refine ((cut e).union (cut f)).subset ?_; rintro k ⟨x,φ,h | h,-⟩; exacts [.inl ⟨φ,h⟩,.inr ⟨φ,h⟩]
    | central e f => refine ((cut e).union (cut f)).subset ?_; rintro k ⟨x,φ,h | h,-⟩; exacts [.inl ⟨φ,h⟩,.inr ⟨φ,h⟩]
  refine (Set.Finite.biUnion (List.finite_toSet π) fun P _ => one P).subset ?_
  rintro k ⟨P,hP,h⟩
  exact mem_biUnion hP h

theorem mix_near {K : Set ℕ} {w₀ : Seeds} {V : Set Seeds} (hV : V ∈ 𝓝 w₀) : {w | mix K w₀ w ∈ V} ∈ 𝓝 w₀ := by
  have c : Continuous fun w : Seeds => mix K w₀ w := by
    refine continuous_pi fun key => ?_
    unfold mix; split_ifs <;> fun_prop
  have e : mix K w₀ w₀ = w₀ := by funext key; unfold mix; split_ifs <;> rfl
  exact c.continuousAt.preimage_mem_nhds (by rwa [e])

end CriticalFK.P1548
#print axioms CriticalFK.P1548.affine_marks
#print axioms CriticalFK.P1548.reads_tag
#print axioms CriticalFK.P1548.tags_finite
