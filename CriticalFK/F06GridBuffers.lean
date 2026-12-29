import CriticalFK.F06GridTiling

/-! # Nested rectangular face buffers -/

namespace CriticalFK.F06.Grid

open Set Function Metric Topology MoT.Top.Moore

def cellBuffer {n : ℕ} (a h r : ℝ) (c : Cell n) : Set ℂ :=
  openRect (a+h*(c.1 : ℕ)-r) (a+h*((c.1 : ℕ)+1)+r)
    (a+h*(c.2 : ℕ)-r) (a+h*((c.2 : ℕ)+1)+r)

def innerRect (n : ℕ) (a h r : ℝ) : Set ℂ :=
  openRect (a+r) (a+h*n-r) (a+r) (a+h*n-r)

def buffer {Y : Type*} [TopologicalSpace Y] {n : ℕ} (ψ : ℂ → Y) (a h r : ℝ) :
    FaceIndex n → Set Y
  | none => (closure (ψ '' innerRect n a h r))ᶜ
  | some c => ψ '' cellBuffer a h r c

theorem buffer_zero {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (ψ : ℂ → Y) (a h : ℝ) : buffer (n := n) ψ a h 0 = face ψ a h := by
  funext f
  cases f <;> simp [buffer,face,innerRect,outerRect,cellBuffer,cellFace]

theorem innerRect_width {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h r : ℝ}
    (hh : 0 < h) (hr : r < h) : a+r < a+h*n-r := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem buffer_isFace {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h r : ℝ} (hh : 0 < h)
    (hr0 : 0 ≤ r) (hrh : r < h) (f : FaceIndex n) : IsFace (buffer ψ a h r f) := by
  cases f with
  | none => exact (exterior_face hY (isFace_embedded_rect hψ
      (innerRect_width hn a hh hrh) (innerRect_width hn a hh hrh))).1
  | some c => exact isFace_embedded_rect hψ (by linarith) (by linarith)

theorem closure_buffer_none {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h r : ℝ} (hh : 0 < h) (hr : r < h) :
    closure (buffer (n := n) ψ a h r none) = (ψ '' innerRect n a h r)ᶜ :=
  (exterior_face hY (isFace_embedded_rect hψ
    (innerRect_width hn a hh hr) (innerRect_width hn a hh hr))).2.2

theorem closure_buffer_some {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ) {n : ℕ} (a : ℝ) {h r : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (c : Cell n) :
    closure (buffer ψ a h r (some c)) = ψ ''
      closedRect (a+h*(c.1 : ℕ)-r) (a+h*((c.1 : ℕ)+1)+r)
        (a+h*(c.2 : ℕ)-r) (a+h*((c.2 : ℕ)+1)+r) :=
  closure_embedded_rect hψ (by linarith) (by linarith)

theorem closure_buffer_subset {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h r s : ℝ} (hh : 0 < h)
    (hr0 : 0 ≤ r) (hrs : r < s) (hsh : s < h) (f : FaceIndex n) :
    closure (buffer ψ a h r f) ⊆ buffer ψ a h s f := by
  cases f with
  | none =>
    rw [closure_buffer_none hY hψ hn a hh (hrs.trans hsh)]
    change (ψ '' innerRect n a h r)ᶜ ⊆ (closure (ψ '' innerRect n a h s))ᶜ
    apply compl_subset_compl.2
    rw [innerRect,closure_embedded_rect hψ
      (innerRect_width hn a hh hsh) (innerRect_width hn a hh hsh)]
    apply image_mono
    intro z hz
    change (_ < z.re ∧ z.re < _) ∧ (_ < z.im ∧ z.im < _)
    change (_ ≤ z.re ∧ z.re ≤ _) ∧ (_ ≤ z.im ∧ z.im ≤ _) at hz
    constructor <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]
  | some c =>
    rw [closure_buffer_some hψ a hh hr0]
    apply image_mono
    intro z hz
    change (_ < z.re ∧ z.re < _) ∧ (_ < z.im ∧ z.im < _)
    change (_ ≤ z.re ∧ z.re ≤ _) ∧ (_ ≤ z.im ∧ z.im ≤ _) at hz
    constructor <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

theorem face_closure_subset_buffer {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h r : ℝ} (hh : 0 < h)
    (hr : 0 < r) (hrh : r < h) (f : FaceIndex n) :
    closure (face ψ a h f) ⊆ buffer ψ a h r f := by
  rw [← buffer_zero ψ a h]
  exact closure_buffer_subset hY hψ hn a hh le_rfl hr hrh f

end CriticalFK.F06.Grid
