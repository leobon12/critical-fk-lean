import CriticalFK.P12Config
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ZeroAtInfty

namespace CriticalFK.P12
variable {α : Type*} [MetricSpace α] {W : Weight α}

abbrev Seq (W : Weight α) := C₀(ℕ, Pointed W)

lemma seq_finite_large (f : Seq W) (ε : ℝ) (hε : 0 < ε) :
    {n | ε ≤ Pointed.height W (f n)}.Finite := by
  have h := Metric.tendsto_nhds.mp (zero_at_infty f) ε hε
  rw [Filter.cocompact_eq_cofinite] at h
  change {n | dist (f n) 0 < ε} ∈ Filter.cofinite at h
  rw [Filter.mem_cofinite] at h
  simpa only [Pointed.dist_zero, compl_setOf, not_lt] using h

lemma seq_finite_fiber (f : Seq W) (a : Pos W) : {n | f n = Pointed.some a}.Finite :=
  (seq_finite_large f (W.w a.val) a.property).subset
    (fun n hn => by change W.w a.val ≤ Pointed.height W (f n); rw [hn]; exact le_rfl)

def decode (f : Seq W) : Config W where
  mult a := Nat.card {n | f n = Pointed.some a}
  finite ε hε := by
    have him : (Pointed.some '' {a : Pos W | ε < W.w a.val ∧
        Nat.card {n | f n = Pointed.some a} ≠ 0}).Finite := by
      apply ((seq_finite_large f ε hε).image f).subset
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨⟨n, hn⟩⟩ := (Nat.card_ne_zero.mp ha.2).1
      exact ⟨n, by change ε ≤ Pointed.height W (f n); rw [hn]; exact ha.1.le, hn⟩
    exact him.of_finite_image (fun a _ b _ h => Pointed.some.inj h)

structure Representation (m : Config W) (f : Seq W) where
  index : Occ m.mult → ℕ
  injective : Function.Injective index
  value : ∀ i, f (index i) = Pointed.some i.val.1
  covers : ∀ n, f n ≠ 0 → ∃ i, index i = n

lemma Representation.some_at {m : Config W} {f : Seq W} (R : Representation m f)
    {n : ℕ} {a : Pos W} (h : f n = Pointed.some a) :
    ∃ i, R.index i = n ∧ i.val.1 = a := by
  obtain ⟨i, hi⟩ := R.covers n (by rw [h]; intro hzero; cases hzero)
  exact ⟨i, hi, Pointed.some.inj ((R.value i).symm.trans ((congrArg f hi).trans h))⟩

def fiberEquiv (f : Seq W) (a : Pos W) :
    {n | f n = Pointed.some a} ≃ Fin ((decode f).mult a) := by
  letI : Fintype {n | f n = Pointed.some a} := (seq_finite_fiber f a).fintype
  exact Fintype.equivFinOfCardEq (by simp [decode, Nat.card_eq_fintype_card])

def decodeRep (f : Seq W) : Representation (decode f) f where
  index i := ((fiberEquiv f i.val.1).symm ⟨i.val.2, i.property⟩).val
  value i := ((fiberEquiv f i.val.1).symm ⟨i.val.2, i.property⟩).property
  injective := by
    rintro ⟨⟨a, i⟩, hi⟩ ⟨⟨b, j⟩, hj⟩ h
    have ha := ((fiberEquiv f a).symm ⟨i, hi⟩).property
    have hb := ((fiberEquiv f b).symm ⟨j, hj⟩).property
    have hab : a = b := Pointed.some.inj (ha.symm.trans ((congrArg f h).trans hb))
    subst b
    have hij := (fiberEquiv f a).symm.injective (Subtype.ext h)
    exact Subtype.ext (Prod.ext rfl (congrArg Fin.val hij))
  covers n hn := by
    cases h : f n with
    | none => exact (hn h).elim
    | some a =>
      let i := fiberEquiv f a ⟨n, h⟩
      refine ⟨⟨(a, i.val), i.isLt⟩, ?_⟩
      exact congrArg Subtype.val ((fiberEquiv f a).symm_apply_apply ⟨n, h⟩)

lemma Representation.decode_eq {m : Config W} {f : Seq W} (R : Representation m f) :
    decode f = m := by
  classical
  apply Config.ext
  funext a
  let g : Fin (m.mult a) → {n | f n = Pointed.some a} := fun i =>
    ⟨R.index ⟨(a, i.val), i.isLt⟩, R.value ⟨(a, i.val), i.isLt⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      have hij := R.injective (congrArg Subtype.val h)
      exact Fin.ext (congrArg (fun i : Occ m.mult => i.val.2) hij)
    · intro n
      obtain ⟨i, hi, hia⟩ := R.some_at n.property
      refine ⟨⟨i.val.2, by rw [← hia]; exact i.property⟩, ?_⟩
      apply Subtype.ext
      have he : (⟨(a, i.val.2), by rw [← hia]; exact i.property⟩ : Occ m.mult) = i :=
        Subtype.ext (Prod.ext hia.symm rfl)
      change R.index _ = n.val
      rw [he, hi]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm.trans (Nat.card_fin _)

lemma representation_exists (m : Config W) : ∃ f : Seq W, Nonempty (Representation m f) := by
  classical
  letI := Encodable.ofCountable (Occ m.mult)
  let e : Occ m.mult → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  let v : ℕ → Pointed W := fun n =>
    if h : ∃ i, e i = n then Pointed.some h.choose.val.1 else 0
  have hv (i : Occ m.mult) : v (e i) = Pointed.some i.val.1 := by
    dsimp [v]
    rw [dif_pos ⟨i, rfl⟩]
    have h : (Exists.choose (show ∃ j, e j = e i from ⟨i, rfl⟩)) = i :=
      he (Exists.choose_spec (show ∃ j, e j = e i from ⟨i, rfl⟩))
    rw [h]
  have hvc : ∀ n, v n ≠ 0 → ∃ i, e i = n := by
    intro n hn
    by_contra h
    exact hn (by simp only [v, dif_neg h])
  have hlim : Tendsto v (cocompact ℕ) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [Filter.cocompact_eq_cofinite]
    change {n | dist (v n) 0 < ε} ∈ Filter.cofinite
    rw [Filter.mem_cofinite]
    apply ((m.finite_occurrences (ε / 2) (by positivity)).image e).subset
    intro n hn
    have hn' : ε ≤ Pointed.height W (v n) := by
      simpa only [mem_compl_iff, mem_setOf_eq, Pointed.dist_zero, not_lt] using hn
    have hne : v n ≠ 0 := (Pointed.height_pos_iff W (v n)).mp (hε.trans_le hn')
    obtain ⟨i, hi⟩ := hvc n hne
    refine ⟨i, ?_, hi⟩
    rw [← hi, hv] at hn'
    change ε / 2 < W.w i.val.1.val
    change ε ≤ W.w i.val.1.val at hn'
    linarith
  let f : Seq W := ⟨⟨v, continuous_of_discreteTopology⟩, hlim⟩
  exact ⟨f, ⟨⟨e, he, hv, hvc⟩⟩⟩

lemma decode_surjective : Function.Surjective (decode : Seq W → Config W) := by
  intro m
  obtain ⟨f, ⟨R⟩⟩ := representation_exists m
  exact ⟨f, R.decode_eq⟩

def seqPerm (f : Seq W) (e : Equiv.Perm ℕ) : Seq W :=
  ⟨⟨fun n => f (e n), continuous_of_discreteTopology⟩, by
    apply (zero_at_infty f).comp
    simpa only [Filter.cocompact_eq_cofinite] using e.injective.tendsto_cofinite⟩

def Representation.perm {m : Config W} {f : Seq W} (R : Representation m f)
    (e : Equiv.Perm ℕ) : Representation m (seqPerm f e) where
  index i := e.symm (R.index i)
  injective := e.symm.injective.comp R.injective
  value i := by change f (e (e.symm (R.index i))) = _; rw [e.apply_symm_apply, R.value]
  covers n hn := by
    obtain ⟨i, hi⟩ := R.covers (e n) hn
    exact ⟨i, by rw [hi, e.symm_apply_apply]⟩

lemma decode_perm (f : Seq W) (e : Equiv.Perm ℕ) : decode (seqPerm f e) = decode f :=
  ((decodeRep f).perm e).decode_eq

end CriticalFK.P12
