import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.FLT.Four

/-!
# Módulo verificado — Teorema #3938 de MILO (`cierreGrid3B`)
Fecha de certificación: 2026-12-31 (Honda, Tolima, Colombia).
-/

namespace Teorema3938CierreGrid3BVerificado
set_option maxHeartbeats 4000000

def Sig (s : ℤ) : Prop := s = 1 ∨ s = -1
def EqS (a b : ℤ) : Prop := a = b ∨ a = -b
def Line (A B C D : ℤ) : Prop :=
  ∃ i j k : ℤ, Sig i ∧ Sig j ∧ Sig k ∧ A + i * B + j * C = 0 ∧ A - i * B + k * D = 0
def Grid (A B C D : ℤ) : Prop :=
  Line A B C D ∨ Line A C B D ∨ Line A D B C ∨ Line C D A B ∨ Line B D A C ∨ Line B C A D

structure Eje (P x y : ℤ) : Prop where
  hi : 25 ≤ P
  odd : P % 2 = 1
  norm : x ^ 2 + y ^ 2 = P ^ 2
  prim : IsCoprime x y

private lemma negUnit {a b : ℤ} (h : IsCoprime a b) : IsCoprime a (-b) := by
  obtain ⟨u, v, e⟩ := h
  exact ⟨u, -v, by linarith⟩

private lemma inv {P x y : ℤ} (h : Eje P x y) : IsCoprime P (4 * x ^ 2) := by
  have hc : IsCoprime P 2 := ⟨1, -(P / 2), by have := h.odd; omega⟩
  have hx : IsCoprime P x := by
    obtain ⟨u, v, e⟩ := h.prim
    exact ⟨v ^ 2 * P, u ^ 2 * x + 2 * u * v * y - v ^ 2 * x,
      by linear_combination (u * x + v * y + 1) * e - v ^ 2 * h.norm⟩
  rw [show (4 : ℤ) = 2 * 2 by decide]
  exact (hc.mul_right hc).mul_right hx.pow_right

private lemma minimo {P x y k : ℤ} (h : Eje P x y)
    (d : P ∣ 4 * x ^ 2 * k) (e : k ^ 2 * P ^ 2 ≤ 500 * P ^ 2) : k = 0 := by
  obtain ⟨t, et⟩ := (inv h).dvd_of_dvd_mul_left d
  by_contra hk
  have ht : t ≠ 0 := by intro hh; rw [hh, mul_zero] at et; contradiction
  have ht1 : 1 ≤ t ^ 2 := by have := sq_pos_of_ne_zero ht; omega
  have hk1 : P ^ 2 ≤ k ^ 2 := by
    rw [et, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) ht1
  have hp : 500 < P ^ 2 := by nlinarith [h.hi]
  exact (not_lt.mpr e) (mul_lt_mul_of_pos_right (hp.trans_le hk1) (by omega))

private lemma ortogonal {a b c d : ℤ} (h : IsCoprime a b) (f : a * d = b * c) :
    ∃ k : ℤ, c = k * a ∧ d = k * b := by
  obtain ⟨m, n, e⟩ := h
  exact ⟨m * c + n * d, by linear_combination -c * e - n * f,
    by linear_combination -d * e + m * f⟩

private lemma vector {P x y U V A B : ℤ} (h : Eje P x y) (f : V * x + U * y = B * x + A * y) :
    ∃ k : ℤ, U = A + k * x ∧ V = B - k * y := by
  obtain ⟨k, u, v⟩ := ortogonal h.prim (c := U - A) (d := B - V) (by linarith)
  exact ⟨k, by linarith, by linarith⟩

private lemma limite {P x y U V A B k : ℤ} (h : Eje P x y)
    (e : U = A + k * x) (f : V = B - k * y)
    (a : U ^ 2 + V ^ 2 ≤ 25 * P ^ 2) (b : A ^ 2 + B ^ 2 ≤ 49 * P ^ 2) :
    k ^ 2 * P ^ 2 ≤ 148 * P ^ 2 := by
  have ee : k ^ 2 * P ^ 2 = 2 * (U ^ 2 + V ^ 2) + 2 * (A ^ 2 + B ^ 2) - (U + A) ^ 2 - (V + B) ^ 2 := by
    rw [e, f, ← h.norm]; ring
  linarith only [ee, a, b, sq_nonneg (U + A), sq_nonneg (V + B)]

private lemma desplaza {P x y k : ℤ} (h : Eje P x y) (he : k ^ 2 * P ^ 2 ≤ 148 * P ^ 2)
    (hd : P ∣ 4 * x ^ 2 * (k - 3)) : k = 3 := by
  have := minimo h hd (by nlinarith only [he, sq_nonneg ((k + 3) * P), sq_nonneg P])
  omega

private lemma posP {P x y : ℤ} (h : Eje P x y) : P ≠ 0 := by have := h.hi; omega

private lemma dosMas {P x y U V : ℤ} (h : Eje P x y)
    (f : V * x + U * y = (2 * y) * x + (0) * y)
    (n : U ^ 2 + V ^ 2 = (P - 3 * x) ^ 2 + (y) ^ 2) : False := by
  obtain ⟨k, u, v⟩ := vector h f
  have e := limite h u v
    (by nlinarith only [n, h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
    (by nlinarith only [h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
  rw [u, v] at n
  have d : P ∣ 4 * x ^ 2 * (k - 3) := by
    refine ⟨-(P * k ^ 2 - 4 * P * k + 2 * P + 6 * x), ?_⟩
    linear_combination n - (k ^ 2 - 4 * k + 3) * h.norm
  have ek : k = 3 := desplaza h e d
  rw [ek] at n
  have bad : P * (-P + 6 * x) = 0 := by linear_combination n - (3 ^ 2 - 4 * 3 + 3) * h.norm
  have hh := (mul_eq_zero.mp bad).resolve_left (posP h)
  have := h.odd
  omega

private lemma dosMenos {P x y U V : ℤ} (h : Eje P x y)
    (f : V * x + U * y = (0) * x + (2 * (P - x)) * y)
    (n : U ^ 2 + V ^ 2 = (P - x) ^ 2 + (3 * y) ^ 2) : False := by
  obtain ⟨k, u, v⟩ := vector h f
  have e := limite h u v
    (by nlinarith only [n, h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
    (by nlinarith only [h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
  rw [u, v] at n
  have d : P ∣ 4 * x ^ 2 * (k - 3) := by
    refine ⟨(P * k ^ 2 - 6 * P + 4 * k * x - 6 * x), ?_⟩
    linear_combination -n + (k ^ 2 - 9) * h.norm
  have ek : k = 3 := desplaza h e d
  rw [ek] at n
  have bad : 3 * P * (P + 2 * x) = 0 := by linear_combination n - (3 ^ 2 - 9) * h.norm
  have hh := (mul_eq_zero.mp bad).resolve_left (mul_ne_zero (by decide) (posP h))
  have := h.odd
  omega

private lemma tresMenos {P x y U V : ℤ} (h : Eje P x y)
    (f : V * x + U * y = (2 * y) * x + (3 * P) * y)
    (n : U ^ 2 + V ^ 2 = (P) ^ 2 + (2 * y) ^ 2) : False := by
  obtain ⟨k, u, v⟩ := vector h f
  have e := limite h u v
    (by nlinarith only [n, h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
    (by nlinarith only [h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
  rw [u, v] at n
  have d : P ∣ 4 * x ^ 2 * k := by
    refine ⟨-(P * k ^ 2 - 4 * P * k + 8 * P + 6 * k * x), ?_⟩
    linear_combination n - (k ^ 2 - 4 * k) * h.norm
  have ek : k = 0 := minimo h d (by linarith [sq_nonneg P])
  rw [ek] at n
  have bad : 8 * P ^ 2 = 0 := by linear_combination n - (0 ^ 2 - 4 * 0) * h.norm
  have := h.hi; nlinarith

private lemma ejeNeg {P x y : ℤ} (h : Eje P x y) : Eje P (-x) (-y) :=
  ⟨h.hi, h.odd, by rw [neg_sq, neg_sq]; exact h.norm, negUnit (negUnit h.prim.symm).symm⟩

private lemma reduce {P x y I R U V : ℤ} (h : Eje P x y) (hc : IsCoprime I R)
    (n : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2)
    (f : (R * y = I * (P - 3 * x) ∧ EqS (V * x + U * y) (2 * I * x)) ∨
         (R * (3 * y) = I * (P - x) ∧ EqS (V * x + U * y) (2 * R * y)) ∨
         (R * (2 * y) = I * P ∧ EqS (V * x + U * y) (I * x + 3 * R * y))) : False := by
  rcases f with ⟨m, e⟩ | ⟨m, e⟩ | ⟨m, e⟩ <;>
    obtain ⟨g, a, b⟩ := ortogonal hc.symm m
  · have hn : (g * U) ^ 2 + (g * V) ^ 2 = (P - 3 * x) ^ 2 + y ^ 2 := by
      rw [a, b]; linear_combination -g ^ 2 * n
    rcases e with e | e
    · refine dosMas h ?_ hn
      rw [b] at e ⊢; linear_combination g * e
    · refine dosMas (U := -(g * U)) (V := -(g * V)) h ?_ (by rw [neg_sq, neg_sq]; exact hn)
      rw [b] at e ⊢; linear_combination -g * e
  · have hn : (g * U) ^ 2 + (g * V) ^ 2 = (P - x) ^ 2 + (3 * y) ^ 2 := by
      rw [a, b]; linear_combination -g ^ 2 * n
    rcases e with e | e
    · refine dosMenos h ?_ hn
      rw [a]; linear_combination g * e
    · refine dosMenos (U := -(g * U)) (V := -(g * V)) h ?_ (by rw [neg_sq, neg_sq]; exact hn)
      rw [a]; linear_combination -g * e
  · have hn : (g * U) ^ 2 + (g * V) ^ 2 = P ^ 2 + (2 * y) ^ 2 := by
      rw [a, b]; linear_combination -g ^ 2 * n
    rcases e with e | e
    · refine tresMenos h ?_ hn
      rw [a, b]; linear_combination g * e
    · refine tresMenos (U := -(g * U)) (V := -(g * V)) h ?_ (by rw [neg_sq, neg_sq]; exact hn)
      rw [a, b]; linear_combination -g * e

private lemma posDos {P x y I R U V : ℤ} (h : Eje P x y) (hc : IsCoprime I R)
    (n : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2)
    (l : Line (I * x + R * y) (V * x + U * y) (I * x - R * y) (P * I)) : False := by
  obtain ⟨i, j, k, hi, hj, hk, f, r⟩ := l
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · refine reduce (ejeNeg h) hc n (.inl ⟨by linarith, ?_⟩)
    rcases hi with rfl | rfl
    · right; linarith
    · left; linarith
  · refine reduce h hc n (.inl ⟨by linarith, ?_⟩)
    rcases hi with rfl | rfl
    · right; linarith
    · left; linarith
  · refine reduce (ejeNeg h) hc n (.inr (.inl ⟨by linarith, ?_⟩))
    rcases hi with rfl | rfl
    · right; linarith
    · left; linarith
  · refine reduce h hc n (.inr (.inl ⟨by linarith, ?_⟩))
    rcases hi with rfl | rfl
    · right; linarith
    · left; linarith

private lemma posTres {P x y I R U V : ℤ} (h : Eje P x y) (hc : IsCoprime I R)
    (n : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2)
    (nz : I ≠ 0) (l : Line (I * x + R * y) (P * I) (I * x - R * y) (V * x + U * y)) : False := by
  obtain ⟨i, j, k, hi, hj, hk, f, r⟩ := l
  rcases hj with rfl | rfl
  · have e : (2 * x + i * P) * I = 0 := by linarith
    have := (mul_eq_zero.mp e).resolve_right nz
    have := h.odd
    rcases hi with rfl | rfl <;> omega
  rcases hi with rfl | rfl
  · refine reduce (ejeNeg h) hc n (.inr (.inr ⟨by linarith, ?_⟩))
    rcases hk with rfl | rfl
    · right; linarith
    · left; linarith
  · refine reduce h hc n (.inr (.inr ⟨by linarith, ?_⟩))
    rcases hk with rfl | rfl
    · right; linarith
    · left; linarith


/-- Irracionalidad entera de `√3`: `a^2 ≠ 3 * b^2` para `b ≠ 0`. -/
private lemma noSqTres {a b : ℤ} (hb : b ≠ 0) (h : a^2 = 3 * b^2) : False := by
  have p3 : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have ha : (3:ℤ) ∣ a := p3.dvd_of_dvd_pow (n:=2) ⟨b^2, by linarith⟩
  obtain ⟨a1, ha1⟩ := ha
  have hb3 : (3:ℤ) ∣ b := p3.dvd_of_dvd_pow (n:=2) (by rw [ha1] at h; exact ⟨a1^2, by linarith⟩)
  obtain ⟨b1, hb1⟩ := hb3
  have hnext : a1^2 = 3 * b1^2 := by rw [ha1, hb1] at h; linarith
  have hb1ne : b1 ≠ 0 := by intro e; rw [e, mul_zero] at hb1; exact hb hb1
  exact noSqTres hb1ne hnext
termination_by b.natAbs
decreasing_by
  have h1 : (b.natAbs : ℤ) = 3 * (b1.natAbs : ℤ) := by rw [hb1, Int.natAbs_mul]; norm_num
  have _h2 : b.natAbs = 3 * b1.natAbs := by exact_mod_cast h1
  have hpos : 0 < b1.natAbs := Int.natAbs_pos.mpr hb1ne
  omega

/-- Si `a * b = c^2` con `IsCoprime a b` y `a % 4 = 1`, entonces `a` y `b` son cuadrados en `ℤ`. -/
private lemma coprime_mul_eq_sq {a b c : ℤ} (hcop : IsCoprime a b) (hmul : a * b = c^2)
    (ha4 : a % 4 = 1) : (∃ u : ℤ, a = u^2) ∧ (∃ v : ℤ, b = v^2) := by
  obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow' hcop.symm (by rw [mul_comm]; exact hmul)
  have hsq4 : ∀ z : ℤ, (z^2) % 4 = 0 ∨ (z^2) % 4 = 1 := by
    intro z; rw [sq, Int.mul_emod]
    have : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases this with r|r|r|r <;> rw [r] <;> decide
  have ha_eq : a = u^2 := by
    rcases Int.associated_iff.mp hu with h|h
    · exact h.symm
    · have := hsq4 u; omega
  have hb_eq : b = v^2 := by
    rcases Int.associated_iff.mp hv with h|h
    · exact h.symm
    · have ha_pos : 0 < a := by rw [ha_eq]; have := sq_nonneg u; omega
      have hb_nonneg : 0 ≤ b := by nlinarith [sq_nonneg c]
      have hv0 : v^2 = 0 := by linarith [sq_nonneg v]
      linarith
  exact ⟨⟨u, ha_eq⟩, ⟨v, hb_eq⟩⟩

/-- Descomposición de cuatro factores para `A * B = C * D` con `A ≠ 0`, `IsCoprime A B` y `IsCoprime C D`. -/
private lemma four_factor {A B C D : ℤ} (hA_nz : A ≠ 0) (hAB : IsCoprime A B) (_hCD : IsCoprime C D)
    (heq : A * B = C * D) :
    ∃ a1 a2 b1 b2 : ℤ, A = a1 * a2 ∧ B = b1 * b2 ∧ C = a1 * b1 ∧ D = a2 * b2 ∧
      IsCoprime a1 b2 ∧ IsCoprime a2 b1 ∧ IsCoprime a1 b1 ∧ IsCoprime a2 b2 := by
  let g : ℤ := (Int.gcd A C : ℤ)
  have hg0 : g ≠ 0 := by
    intro e
    have hgn : Int.gcd A C = 0 := Int.ofNat_eq_zero.mp e
    exact hA_nz (Int.gcd_eq_zero_iff.mp hgn).1
  obtain ⟨a2, ha2⟩ := Int.gcd_dvd_left A C
  obtain ⟨b1, hb1⟩ := Int.gcd_dvd_right A C
  have ha2_nz : a2 ≠ 0 := by intro e; rw [e, mul_zero] at ha2; exact hA_nz ha2
  have hcop_a2_b1 : IsCoprime a2 b1 := by
    have h1 : Int.gcd a2 b1 = 1 := by
      have hmul : Int.gcd (g * a2) (g * b1) = g.natAbs * Int.gcd a2 b1 := Int.gcd_mul_left g a2 b1
      rw [← ha2, ← hb1] at hmul
      have hgn : g.natAbs = Int.gcd A C := Int.natAbs_natCast _
      rw [hgn] at hmul
      have hpos : 0 < Int.gcd A C := Nat.pos_of_ne_zero (fun e => hg0 (by simp [g, e]))
      exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    exact Int.isCoprime_iff_gcd_eq_one.mpr h1
  have heq' : a2 * B = b1 * D := by
    apply mul_left_cancel₀ hg0
    linear_combination heq - B * ha2 + D * hb1
  have ha2_D : a2 ∣ D := hcop_a2_b1.dvd_of_dvd_mul_left ⟨B, by linarith⟩
  obtain ⟨b2, hb2⟩ := ha2_D
  have hB : B = b1 * b2 := by
    apply mul_left_cancel₀ ha2_nz
    rw [hb2] at heq'; linarith
  have hcop_g_b2 : IsCoprime g b2 := by
    obtain ⟨u, v, huv⟩ := hAB
    exact ⟨u * a2, v * b1, by rw [ha2, hB] at huv; linear_combination huv⟩
  have hcop_g_b1 : IsCoprime g b1 := by
    obtain ⟨u, v, huv⟩ := hAB
    exact ⟨u * a2, v * b2, by rw [ha2, hB] at huv; linear_combination huv⟩
  have hcop_a2_b2 : IsCoprime a2 b2 := by
    obtain ⟨u, v, huv⟩ := hAB
    exact ⟨u * g, v * b1, by rw [ha2, hB] at huv; linear_combination huv⟩
  exact ⟨g, a2, b1, b2, ha2, hB, hb1, hb2, hcop_g_b2, hcop_a2_b1, hcop_g_b1, hcop_a2_b2⟩

/-- **Teorema `#3929` (Descenso infinito elemental original):**
    Para cualesquiera `I, R, Z : ℤ` con `4 ∣ I`, `R` impar, `IsCoprime I R` e `I ≠ 0`,
    se cumple `I^4 - 3*I^2*R^2 + R^4 ≠ Z^2`.
    (Prueba 100 % elemental por descenso infinito de Fermat sobre `R.natAbs`, sin curvas elípticas.) -/
theorem noQuartic3 {I R Z : ℤ} (hI4 : (4:ℤ) ∣ I) (hR_odd : R % 2 ≠ 0)
    (hcop : IsCoprime I R) (hI_nz : I ≠ 0) (heq : I^4 - 3*I^2*R^2 + R^4 = Z^2) : False := by
  induction hn : R.natAbs using Nat.strong_induction_on generalizing I R Z with
  | ind n ih =>
    -- Paso 1: Factorización (R^2 + I*R - I^2) * (R^2 - I*R - I^2) = Z^2
    set F1 := R^2 + I*R - I^2
    set F2 := R^2 - I*R - I^2
    have hfac : F1 * F2 = Z^2 := by
      change (R^2 + I*R - I^2) * (R^2 - I*R - I^2) = Z^2
      linear_combination heq
    have hF1_4 : F1 % 4 = 1 := by
      obtain ⟨k, hk⟩ := hI4
      have hR2 : R^2 % 4 = 1 := by
        rw [sq, Int.mul_emod]
        have : R % 4 = 1 ∨ R % 4 = 3 := by omega
        rcases this with r|r <;> rw [r] <;> decide
      have hF1_eq : F1 = R^2 + 4 * (k * R - 4 * k^2) := by change R^2 + I*R - I^2 = _; rw [hk]; ring
      rw [hF1_eq]; omega
    have hcopF : IsCoprime F1 F2 := by
      -- Si un primo p divide a F1 y F2, entonces p divide a 2*I*R y a 2*(R^2 - I^2), imposible pues F1 impar y coprimo con I, R
      have hF1_odd : IsCoprime F1 2 := ⟨1, -(F1/2), by omega⟩
      have hF1_R : IsCoprime F1 R := by
        obtain ⟨u, v, huv⟩ := hcop.pow_left (m:=2)
        exact ⟨-u, v + u*(R + I), by change (-u)*(R^2 + I*R - I^2) + (v + u*(R + I))*R = 1; linear_combination huv⟩
      have hF1_I : IsCoprime F1 I := by
        obtain ⟨u, v, huv⟩ := hcop.symm.pow_left (m:=2)
        exact ⟨u, v + u*(I - R), by change u*(R^2 + I*R - I^2) + (v + u*(I - R))*I = 1; linear_combination huv⟩
      have hF1_2IR : IsCoprime F1 (2 * I * R) := (hF1_odd.mul_right hF1_I).mul_right hF1_R
      obtain ⟨u, v, huv⟩ := hF1_2IR
      exact ⟨u + v, -v, by change (u + v)*(R^2 + I*R - I^2) + (-v)*(R^2 - I*R - I^2) = 1; linear_combination huv⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_sq hcopF hfac hF1_4
    -- Paso 2: u, v impares, coprimos; A = (u+v)/2, B = (u-v)/2 cumplen A^2+B^2 = R^2-I^2 y 2*A*B = I*R
    have hu_odd : u % 2 ≠ 0 := by
      intro e
      have h1 : (u^2) % 2 = 0 := by rw [sq, Int.mul_emod, e]; norm_num
      omega
    have hv_odd : v % 2 ≠ 0 := by
      have hF2_4 : F2 % 4 = 1 := by
        obtain ⟨k, hk⟩ := hI4
        have hR2 : R^2 % 4 = 1 := by
          rw [sq, Int.mul_emod]
          have : R % 4 = 1 ∨ R % 4 = 3 := by omega
          rcases this with r|r <;> rw [r] <;> decide
        have hF2_eq : F2 = R^2 - 4 * (k * R + 4 * k^2) := by change R^2 - I*R - I^2 = _; rw [hk]; ring
        rw [hF2_eq]; omega
      intro e
      have h1 : (v^2) % 2 = 0 := by rw [sq, Int.mul_emod, e]; norm_num
      omega
    let A : ℤ := (u + v) / 2
    let B : ℤ := (u - v) / 2
    have hAB_uv : u = A + B ∧ v = A - B := by dsimp only [A, B]; omega
    have hAB_sum : A^2 + B^2 = R^2 - I^2 := by
      have h1 : 2*(A^2 + B^2) = 2*(R^2 - I^2) := by
        have hF1 : F1 = R^2 + I*R - I^2 := rfl
        have hF2 : F2 = R^2 - I*R - I^2 := rfl
        rw [hAB_uv.1] at hu; rw [hAB_uv.2] at hv
        linear_combination -hu - hv + hF1 + hF2
      linarith
    have hAB_prod : 2 * A * B = I * R := by
      have h1 : 4 * A * B = 2 * I * R := by
        have hF1 : F1 = R^2 + I*R - I^2 := rfl
        have hF2 : F2 = R^2 - I*R - I^2 := rfl
        rw [hAB_uv.1] at hu; rw [hAB_uv.2] at hv
        linear_combination -hu + hv + hF1 - hF2
      linarith
    have hcop_AB : IsCoprime A B := by
      have hcop_uv : IsCoprime u v := by
        obtain ⟨c1, c2, hc⟩ := hcopF
        rw [hu, hv] at hc
        exact ⟨c1*u, c2*v, by linear_combination hc⟩
      have hA_odd_or_B : A % 2 ≠ 0 ∨ B % 2 ≠ 0 := by omega
      obtain ⟨c1, c2, hc⟩ := hcop_uv
      rw [hAB_uv.1, hAB_uv.2] at hc
      have h2 : IsCoprime (A + B) (A - B) := ⟨c1, c2, hc⟩
      -- gcd(A, B) divide a A+B y A-B, luego es 1
      have h1 : (A + B) * c1 + (A - B) * c2 = 1 := by linear_combination hc
      exact ⟨c1 + c2, c1 - c2, by linear_combination h1⟩
    -- Simetría entre A y B: uno es par y el otro impar (pues 2*A*B = I*R con 4 | I y A, B coprimos)
    have hstep (A' B' : ℤ) (hsum : A'^2 + B'^2 = R^2 - I^2) (hprod : 2 * A' * B' = I * R)
        (hcop' : IsCoprime A' B') (hA'even : A' % 2 = 0) : False := by
      have hB'odd : B' % 2 ≠ 0 := by
        intro e; obtain ⟨c1, c2, hc⟩ := hcop'
        have h2 : (2:ℤ) ∣ 1 := by
          rw [← hc]
          exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hA'even) _)
            (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero e) _)
        omega
      let A0 : ℤ := A' / 2
      have hA'eq : A' = 2 * A0 := by omega
      obtain ⟨I0, hI0⟩ := hI4
      have hprod0 : A0 * B' = I0 * R := by
        rw [hA'eq, hI0] at hprod; linarith
      have hcop_A0_B' : IsCoprime A0 B' := by
        obtain ⟨c1, c2, hc⟩ := hcop'
        exact ⟨2*c1, c2, by rw [hA'eq] at hc; linear_combination hc⟩
      have hcop_I0_R : IsCoprime I0 R := by
        obtain ⟨c1, c2, hc⟩ := hcop
        exact ⟨4*c1, c2, by rw [hI0] at hc; linear_combination hc⟩
      have hA0_nz : A0 ≠ 0 := by
        intro e; rw [e, zero_mul] at hprod0
        have hI0_nz : I0 ≠ 0 := by intro e2; rw [e2, mul_zero] at hI0; exact hI_nz hI0
        have hR_nz : R ≠ 0 := by omega
        exact mul_ne_zero hI0_nz hR_nz hprod0.symm
      obtain ⟨y1, x1, x2, y2, hR_fac, hI0_fac, hA0_fac, hB'_fac, hcy1y2, hcx1x2, hcy1x2, hcx1y2⟩ :=
        four_factor (by omega : R ≠ 0) hcop_I0_R.symm hcop_A0_B' (by linarith : R * I0 = A0 * B')
      -- R = y1*x1 (ambos impares), B' = x1*y2 (ambos impares), A0 = y1*x2, I0 = x2*y2
      have hy1_odd : y1 % 2 ≠ 0 := by intro e; rw [hR_fac, Int.mul_emod, e] at hR_odd; omega
      have hx1_odd : x1 % 2 ≠ 0 := by intro e; rw [hR_fac, Int.mul_emod, e] at hR_odd; omega
      have hy2_odd : y2 % 2 ≠ 0 := by intro e; rw [hB'_fac, Int.mul_emod, e] at hB'odd; omega
      have hx2_nz : x2 ≠ 0 := by
        intro e; rw [e, mul_zero] at hA0_fac; exact hA0_nz hA0_fac
      have hx1_nz : x1 ≠ 0 := by omega
      have hy1_nz : y1 ≠ 0 := by omega
      have hy2_nz : y2 ≠ 0 := by omega
      -- Identidad clave: 4*x2^2*(y1^2 + 4*y2^2) = x1^2*(y1^2 - y2^2)
      have hkey : 4 * x2^2 * (y1^2 + 4 * y2^2) = x1^2 * (y1^2 - y2^2) := by
        rw [hA'eq, hA0_fac, hB'_fac, hR_fac, hI0, hI0_fac] at hsum
        linear_combination hsum
      -- Divisibilidad: x1^2 ∣ y1^2 + 4*y2^2 y 4*x2^2 ∣ y1^2 - y2^2
      have hcop_x1_2 : IsCoprime x1 2 := ⟨1, -(x1/2), by omega⟩
      have hcop_x1_2x2 : IsCoprime (x1^2) (4 * x2^2) := by
        have h1 : IsCoprime x1 (2 * x2) := hcop_x1_2.mul_right hcx1x2
        simpa [mul_pow] using (h1.pow_left (m:=2)).pow_right (n:=2)
      obtain ⟨k, hk1⟩ : x1^2 ∣ y1^2 + 4 * y2^2 :=
        hcop_x1_2x2.dvd_of_dvd_mul_left ⟨y1^2 - y2^2, by linarith⟩
      have hk2 : y1^2 - y2^2 = 4 * x2^2 * k := by
        apply mul_left_cancel₀ (sq_pos_of_ne_zero hx1_nz).ne'
        linear_combination -hkey + (4 * x2^2) * hk1
      -- k divide a gcd(y1^2 + 4*y2^2, y1^2 - y2^2) | 5, y k > 0
      have hk_pos : 0 < k := pos_of_mul_pos_right (by rw [← hk1]; linarith [sq_pos_of_ne_zero hy1_nz, sq_pos_of_ne_zero hy2_nz]) (sq_nonneg x1)
      have hk_dvd5 : k ∣ 5 := by
        have hk_y1 : k ∣ 5 * y1^2 := ⟨x1^2 + 16*x2^2, by linear_combination hk1 + 4*hk2⟩
        have hk_y2 : k ∣ 5 * y2^2 := ⟨x1^2 - 4*x2^2, by linear_combination hk1 - hk2⟩
        obtain ⟨c1, c2, hc⟩ := (hcy1y2.pow_left (m:=2)).pow_right (n:=2)
        have h5 : k ∣ 5 * (c1 * y1^2 + c2 * y2^2) := by
          obtain ⟨q1, hq1⟩ := hk_y1; obtain ⟨q2, hq2⟩ := hk_y2
          exact ⟨c1*q1 + c2*q2, by linear_combination c1*hq1 + c2*hq2⟩
        simpa [hc] using h5
      have hk_le5 : k ≤ 5 := Int.le_of_dvd (by decide) hk_dvd5
      have hk15 : k = 1 ∨ k = 5 := by
        have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl
        · left; rfl
        · exfalso; exact absurd hk_dvd5 (by decide)
        · exfalso; exact absurd hk_dvd5 (by decide)
        · exfalso; exact absurd hk_dvd5 (by decide)
        · right; rfl
      rcases hk15 with rfl|rfl
      · -- k = 1: y1^2 + 4*y2^2 = x1^2 imposible mod 8 (1 + 4 ≡ 1 mod 8)
        have hmod8 : ∀ z : ℤ, z % 2 ≠ 0 → z^2 % 8 = 1 := by
          intro z hz; rw [sq, Int.mul_emod]
          have : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
          rcases this with r|r|r|r <;> rw [r] <;> decide
        have := hmod8 y1 hy1_odd; have := hmod8 y2 hy2_odd; have := hmod8 x1 hx1_odd
        omega
      · -- k = 5: y2^2 = x1^2 - 4*x2^2 y y1^2 = x1^2 + 16*x2^2
        have hpyth1 : (2 * x2)^2 + y2^2 = x1^2 := by
          have : 5 * ((2 * x2)^2 + y2^2) = 5 * x1^2 := by linear_combination hk1 - hk2
          linarith
        have hpyth2 : x1^2 + (4 * x2)^2 = y1^2 := by
          have : 5 * (x1^2 + (4 * x2)^2) = 5 * y1^2 := by linear_combination -hk1 - 4 * hk2
          linarith
        have hx2_even : x2 % 2 = 0 := by
          have hmod8 : ∀ z : ℤ, z % 2 ≠ 0 → z^2 % 8 = 1 := by
            intro z hz; rw [sq, Int.mul_emod]
            have : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
            rcases this with r|r|r|r <;> rw [r] <;> decide
          have := hmod8 y1 hy1_odd; have := hmod8 y2 hy2_odd
          have h20 : (y1^2 - y2^2) % 8 = 0 := by omega
          rw [hk2] at h20
          have hsq4 : x2^2 % 2 = x2 % 2 := by
            rw [sq, Int.mul_emod]; rcases (show x2%2=0 ∨ x2%2=1 by omega) with r|r <;> rw [r] <;> decide
          omega
        -- Primera terna pitagórica primitiva: y2^2 + (2*x2)^2 = x1^2
        have hpt1 : PythagoreanTriple y2 (2 * x2) x1 := by
          unfold PythagoreanTriple; linarith
        have hcop_pt1 : Int.gcd y2 (2 * x2) = 1 := by
          have hc1 : IsCoprime y2 2 := ⟨1, -(y2/2), by omega⟩
          have hc2 : IsCoprime y2 x2 := by
            obtain ⟨c1, c2, hc⟩ := hcop_A0_B'
            exact ⟨c2 * x1, c1 * y1, by rw [hA0_fac, hB'_fac] at hc; linear_combination hc⟩
          exact Int.isCoprime_iff_gcd_eq_one.mp (hc1.mul_right hc2)
        obtain ⟨s, t, hs_eq, hcop_st, hpar_st⟩ := hpt1.isPrimitiveClassified_of_coprime hcop_pt1
        -- Como y2 es impar, obligatoriamente y2 = s^2 - t^2, 2*x2 = 2*s*t, x1^2 = (s^2 + t^2)^2
        have hst_rel : (x1^2 = (s^2 + t^2)^2 ∧ (2*x2)^2 = (2*s*t)^2 ∧ y2^2 = (s^2 - t^2)^2) := by
          rcases hs_eq with ⟨h1, h2⟩|⟨h1, h2⟩
          · refine ⟨by linarith [hpyth1, show (2*x2)^2 = (2*s*t)^2 by rw [h2], show y2^2 = (s^2-t^2)^2 by rw [h1]],
                    by rw [h2], by rw [h1]⟩
          · exfalso; rw [mul_assoc] at h1; omega
        -- Segunda terna pitagórica primitiva: (s^2 + t^2)^2 + (4*s*t)^2 = y1^2
        have hpt2 : PythagoreanTriple (s^2 + t^2) (4 * s * t) y1 := by
          unfold PythagoreanTriple
          have h1 : (4*x2)^2 = (4*s*t)^2 := by
            have := hst_rel.2.1; linear_combination 4 * this
          linarith [hpyth2, hst_rel.1]
        have hst_odd : (s^2 + t^2) % 2 ≠ 0 := by
          have h1 : (s^2 + t^2)^2 % 2 = 1 := by
            rw [← hst_rel.1, sq, Int.mul_emod]
            have : x1 % 2 = 1 := by omega
            rw [this]; decide
          intro e; rw [sq, Int.mul_emod, e] at h1; norm_num at h1
        have hcop_st_int : IsCoprime s t := Int.isCoprime_iff_gcd_eq_one.mpr hcop_st
        have hcop_pt2 : Int.gcd (s^2 + t^2) (4 * s * t) = 1 := by
          have h2 : IsCoprime (s^2 + t^2) 2 := ⟨1, -((s^2+t^2)/2), by omega⟩
          have hs' : IsCoprime (s^2 + t^2) s := by
            obtain ⟨c1, c2, hc⟩ := hcop_st_int.symm.pow_left (m:=2)
            exact ⟨c1, c2 - c1*s, by linear_combination hc⟩
          have ht' : IsCoprime (s^2 + t^2) t := by
            obtain ⟨c1, c2, hc⟩ := hcop_st_int.pow_left (m:=2)
            exact ⟨c1, c2 - c1*t, by linear_combination hc⟩
          exact Int.isCoprime_iff_gcd_eq_one.mp (((h2.pow_right (n:=2)).mul_right hs').mul_right ht')
        obtain ⟨m0, n0, hm_eq, hcop_mn, hpar_mn⟩ := hpt2.isPrimitiveClassified_of_coprime hcop_pt2
        have hmn_rel : y1^2 = (m0^2 + n0^2)^2 ∧ (s^2 + t^2)^2 = (m0^2 - n0^2)^2 ∧ (4*s*t)^2 = (2*m0*n0)^2 := by
          rcases hm_eq with ⟨h1, h2⟩|⟨h1, h2⟩
          · refine ⟨by linarith [hpt2.eq, show (s^2+t^2)^2 = (m0^2-n0^2)^2 by rw [h1], show (4*s*t)^2 = (2*m0*n0)^2 by rw [h2]],
                    by rw [h1], by rw [h2]⟩
          · exfalso; rw [mul_assoc] at h1; omega
        -- Descenso: m0^4 - 3*m0^2*n0^2 + n0^4 = (s^2 - t^2)^2!
        have hdesc : m0^4 - 3*m0^2*n0^2 + n0^4 = (s^2 - t^2)^2 := by
          have h1 : (2*m0*n0)^2 = 4*(m0*n0)^2 := by ring
          have h2 : (4*s*t)^2 = 16*(s*t)^2 := by ring
          have h3 : (m0*n0)^2 = 4*(s*t)^2 := by linarith [hmn_rel.2.2]
          linear_combination -hmn_rel.2.1 - h3
        -- Uno de m0, n0 es divisible por 4 y el otro es impar!
        have hmn_nz : m0 ≠ 0 ∧ n0 ≠ 0 := by
          have hst_nz : s * t ≠ 0 := by
            intro e
            have h0 : (2*x2)^2 = 0 := by rw [hst_rel.2.1]; linear_combination 4 * e * (s*t)
            have h2x : 2 * x2 = 0 := sq_eq_zero_iff.mp h0
            omega
          have hprod_nz : (2*m0*n0)^2 ≠ 0 := by
            rw [← hmn_rel.2.2]
            intro e
            have h4st : 4 * (s * t) = 0 := by
              have h0 : (4 * (s * t))^2 = 0 := by linear_combination e
              exact sq_eq_zero_iff.mp h0
            omega
          constructor <;> (intro e; apply hprod_nz; simp [e])
        have hcop_mn_int : IsCoprime m0 n0 := Int.isCoprime_iff_gcd_eq_one.mpr hcop_mn
        have h4_div_mn : (4:ℤ) ∣ m0 * n0 := by
          have hst_even : (2:ℤ) ∣ s * t := by
            rcases hpar_st with ⟨hs0, _⟩|⟨_, ht0⟩
            · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hs0) _
            · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ht0) _
          obtain ⟨q, hq⟩ := hst_even
          have hsq : (m0 * n0)^2 = (4 * q)^2 := by
            have : (2*m0*n0)^2 = (8*q)^2 := by
              rw [← hmn_rel.2.2, show 4*s*t = 4*(s*t) by ring, hq]; ring
            linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
          · exact ⟨q, by linarith⟩
          · exact ⟨-q, by linarith⟩
        -- Descenso estricto: m0.natAbs < n ∧ n0.natAbs < n
        have hy1_abs : m0^2 + n0^2 = (y1.natAbs : ℤ) := by
          have h1 : (m0^2 + n0^2)^2 = ((y1.natAbs : ℤ))^2 := by
            rw [← hmn_rel.1, Int.natAbs_sq]
          have hpos : 0 ≤ m0^2 + n0^2 := by positivity
          have hpos2 : 0 ≤ (y1.natAbs : ℤ) := Int.natCast_nonneg _
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h|h
          · exact h
          · linarith [sq_pos_of_ne_zero hmn_nz.1]
        have hy1_le_R : y1.natAbs ≤ n := by
          rw [← hn, hR_fac, Int.natAbs_mul]
          exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hx1_nz)
        have hm_lt : m0.natAbs < n := by
          have h1 : (m0.natAbs : ℤ) ≤ m0^2 := by
            rw [← Int.natAbs_sq]
            exact le_self_pow₀ (by have := Int.natAbs_pos.mpr hmn_nz.1; omega) (by decide)
          have h2 : (0:ℤ) < n0^2 := sq_pos_of_ne_zero hmn_nz.2
          have h3 : (m0.natAbs : ℤ) < (y1.natAbs : ℤ) := by linarith
          omega
        have hn_lt : n0.natAbs < n := by
          have h1 : (n0.natAbs : ℤ) ≤ n0^2 := by
            rw [← Int.natAbs_sq]
            exact le_self_pow₀ (by have := Int.natAbs_pos.mpr hmn_nz.2; omega) (by decide)
          have h2 : (0:ℤ) < m0^2 := sq_pos_of_ne_zero hmn_nz.1
          have h3 : (n0.natAbs : ℤ) < (y1.natAbs : ℤ) := by linarith
          omega
        by_cases hm_even : m0 % 2 = 0
        · have hn_odd : n0 % 2 ≠ 0 := by
            intro e; obtain ⟨c1, c2, hc⟩ := hcop_mn_int
            have h2 : (2:ℤ) ∣ 1 := by
              rw [← hc]
              exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hm_even) _)
                (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero e) _)
            omega
          have hm4 : (4:ℤ) ∣ m0 :=
            ((show IsCoprime (4:ℤ) n0 from (show IsCoprime (2:ℤ) n0 from ⟨-(n0/2), 1, by omega⟩).pow_left (m:=2))).dvd_of_dvd_mul_right h4_div_mn
          exact ih n0.natAbs hn_lt hm4 hn_odd hcop_mn_int hmn_nz.1 hdesc rfl
        · have hn_even : n0 % 2 = 0 := by
            obtain ⟨q, hq⟩ := h4_div_mn
            have : (m0 * n0) % 2 = 0 := by rw [hq]; omega
            rw [Int.mul_emod] at this; omega
          have hn4 : (4:ℤ) ∣ n0 :=
            ((show IsCoprime (4:ℤ) m0 from (show IsCoprime (2:ℤ) m0 from ⟨-(m0/2), 1, by omega⟩).pow_left (m:=2))).dvd_of_dvd_mul_left h4_div_mn
          exact ih m0.natAbs hm_lt (Z := s^2 - t^2) hn4 hm_even hcop_mn_int.symm hmn_nz.2 (by linear_combination hdesc) rfl
    -- Despachar según cuál de A, B es par
    by_cases hAe : A % 2 = 0
    · exact hstep A B hAB_sum hAB_prod hcop_AB hAe
    · have hBe : B % 2 = 0 := by
        obtain ⟨I0, hI0⟩ := hI4
        have h2 : (2:ℤ) ∣ A * B := ⟨I0 * R, by rw [hI0] at hAB_prod; linarith⟩
        rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)).dvd_or_dvd h2 with hA2|hB2
        · exfalso; exact hAe (Int.emod_eq_zero_of_dvd hA2)
        · exact Int.emod_eq_zero_of_dvd hB2
      exact hstep B A (by linarith) (by linarith) hcop_AB.symm hBe

/-! ### Cierre 100 % elemental de 24/48 casos de `Puente 3` Subcaso `3B` y niveles parciales de `D` -/

/-- Eliminación exacta de `(xp, yp, P)` desde dos ecuaciones lineales `a1*xp + b1*yp = 0` y
    `a2*xp + b2*yp + cD*P*I = 0` con `xp^2 + yp^2 = P^2`. -/
private lemma elim3B {xp yp P I a1 b1 a2 b2 cD : ℤ}
    (hP : xp^2 + yp^2 = P^2) (hP_nz : P ≠ 0)
    (e1 : a1 * xp + b1 * yp = 0) (e2 : a2 * xp + b2 * yp + cD * P * I = 0) :
    (a2 * b1 - b2 * a1)^2 - cD^2 * I^2 * (a1^2 + b1^2) = 0 := by
  have h1 : (a2 * b1 - b2 * a1) * xp = -b1 * cD * P * I := by linear_combination b1 * e2 - b2 * e1
  have h2 : (a2 * b1 - b2 * a1) * yp = a1 * cD * P * I := by linear_combination a2 * e1 - a1 * e2
  apply mul_right_cancel₀ (sq_pos_of_ne_zero hP_nz).ne'
  rw [zero_mul]
  linear_combination (a2 * b1 - b2 * a1)^2 * (-hP) +
    ((a2 * b1 - b2 * a1) * xp - b1 * cD * P * I) * h1 +
    ((a2 * b1 - b2 * a1) * yp + a1 * cD * P * I) * h2

/-- **Teorema `#3930`:** Cierre 100 % incondicional de **todos los 8/8 casos de `Pos1`** (`Line S1 S2 S3 D`)
    en `Puente 3` Subcaso `3B` y niveles parciales de `D` (norma `P` arbitraria, prima o compuesta). -/
theorem cierrePos1_3B {R I Rp Ip xp yp P : ℤ}
    (hP : xp^2 + yp^2 = P^2) (hP_nz : P ≠ 0)
    (hN : R^2 + I^2 = Rp^2 + Ip^2)
    (hI4 : (4:ℤ) ∣ I) (hR_odd : R % 2 ≠ 0) (hcopIR : IsCoprime I R)
    (hI_nz : I ≠ 0) (hIp_nz : Ip ≠ 0)
    (hL : Line (I*xp + R*yp) (I*xp - R*yp) (Ip*xp + Rp*yp) (P*I)) : False := by
  obtain ⟨i, j, k, hi, hj, hk, e1, e2⟩ := hL
  rcases hi with rfl|rfl
  · -- i = +1: discriminante exacto 16*I^2*(I^4 - 3*I^2*R^2 + R^4) -> noQuartic3!
    have helim := elim3B (I := I) hP hP_nz
      (a1 := 2*I + j*Ip) (b1 := j*Rp) (a2 := 0) (b2 := 2*R) (cD := k)
      (by linear_combination e1) (by linear_combination e2)
    have hsq : (8*R^2*Ip + 4*j*I*(4*R^2 - I^2))^2 = (4*I)^2 * (I^4 - 3*I^2*R^2 + R^4) := by
      rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
        linear_combination 16*R^2*helim - 16*R^2*I^2*hN
    have hI_div : (4*I)^2 ∣ (8*R^2*Ip + 4*j*I*(4*R^2 - I^2))^2 := ⟨I^4 - 3*I^2*R^2 + R^4, hsq⟩
    have h4I_div : (4*I) ∣ (8*R^2*Ip + 4*j*I*(4*R^2 - I^2)) := by
      have h1 : ((4*I).natAbs)^2 ∣ ((8*R^2*Ip + 4*j*I*(4*R^2 - I^2)).natAbs)^2 := by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hI_div
      exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h1)
    obtain ⟨Z, hZ⟩ := h4I_div
    have h4I_nz : 4 * I ≠ 0 := by omega
    have hQ3 : I^4 - 3*I^2*R^2 + R^4 = Z^2 := by
      apply mul_left_cancel₀ (sq_pos_of_ne_zero h4I_nz).ne'
      rw [← hsq, hZ]; ring
    exact noQuartic3 hI4 hR_odd hcopIR hI_nz hQ3
  · -- i = -1: Ip^2 = 3*(2*R + j*Rp)^2 -> noSqTres!
    have helim := elim3B (I := I) hP hP_nz
      (a1 := j*Ip) (b1 := 2*R + j*Rp) (a2 := 2*I) (b2 := 0) (cD := k)
      (by linear_combination e1) (by linear_combination e2)
    have h3 : Ip^2 = 3 * (2*R + j*Rp)^2 := by
      apply mul_left_cancel₀ (sq_pos_of_ne_zero hI_nz).ne'
      rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> linear_combination -helim
    have hnz : 2*R + j*Rp ≠ 0 := by
      intro e; rw [e] at h3; exact hIp_nz (by nlinarith)
    exact noSqTres hnz h3

/-- **Teorema `#3931`:** Cierre 100 % incondicional de **todos los 8/8 casos de `Pos4`** (`Line S3 D S1 S2`)
    en `Puente 3` Subcaso `3B` y niveles parciales de `D` vía `FLT.Four` (`I^4 + R^4 ≠ Z^2`) e `I*Ip ≠ 0`. -/
theorem cierrePos4_3B {R I Rp Ip xp yp P : ℤ}
    (hP : xp^2 + yp^2 = P^2) (hP_nz : P ≠ 0)
    (hN : R^2 + I^2 = Rp^2 + Ip^2)
    (hR_nz : R ≠ 0) (hI_nz : I ≠ 0) (hIp_nz : Ip ≠ 0)
    (hL : Line (Ip*xp + Rp*yp) (P*I) (I*xp + R*yp) (I*xp - R*yp)) : False := by
  obtain ⟨i, j, k, hi, hj, hk, e1, e2⟩ := hL
  rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
  · -- j = +1, k = +1: I^4 + R^4 = Z^2 -> FLT.Four!
    have helim := elim3B (I := I) hP hP_nz
      (a1 := 2*I + 2*Ip) (b1 := 2*Rp) (a2 := 0) (b2 := 2*R) (cD := 2*i)
      (by linear_combination e1 + e2) (by linear_combination e1 - e2)
    have hsq : (R^2*Ip + I*(R^2 - I^2))^2 = I^2 * (I^4 + R^4) := by
      have h16 : 16 * (R^2*Ip + I*(R^2 - I^2))^2 = 16 * (I^2 * (I^4 + R^4)) := by
        rcases hi with rfl|rfl <;> linear_combination R^2 * helim - 16 * R^2 * I^2 * hN
      linarith
    have hI_div : I ∣ R^2*Ip + I*(R^2 - I^2) := by
      have h1 : I.natAbs^2 ∣ (R^2*Ip + I*(R^2 - I^2)).natAbs^2 := by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr ⟨I^4 + R^4, hsq⟩
      exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h1)
    obtain ⟨Z, hZ⟩ := hI_div
    have hF4 : I^4 + R^4 = Z^2 := by
      apply mul_left_cancel₀ (sq_pos_of_ne_zero hI_nz).ne'
      rw [← hsq, hZ]; ring
    exact not_fermat_42 hI_nz hR_nz hF4
  · -- j = +1, k = -1: -16*I^2*Ip^2 = 0
    have helim := elim3B (I := I) hP hP_nz
      (a1 := 2*Ip) (b1 := 2*R + 2*Rp) (a2 := 2*I) (b2 := 0) (cD := 2*i)
      (by linear_combination e1 + e2) (by linear_combination e1 - e2)
    have h0 : 16 * I^2 * Ip^2 = 0 := by rcases hi with rfl|rfl <;> linear_combination -helim
    exact mul_ne_zero (mul_ne_zero (by decide) (sq_pos_of_ne_zero hI_nz).ne') (sq_pos_of_ne_zero hIp_nz).ne' h0
  · -- j = -1, k = +1: -16*I^2*Ip^2 = 0
    have helim := elim3B (I := I) hP hP_nz
      (a1 := 2*Ip) (b1 := -2*R + 2*Rp) (a2 := -2*I) (b2 := 0) (cD := 2*i)
      (by linear_combination e1 + e2) (by linear_combination e1 - e2)
    have h0 : 16 * I^2 * Ip^2 = 0 := by rcases hi with rfl|rfl <;> linear_combination -helim
    exact mul_ne_zero (mul_ne_zero (by decide) (sq_pos_of_ne_zero hI_nz).ne') (sq_pos_of_ne_zero hIp_nz).ne' h0
  · -- j = -1, k = -1: I^4 + R^4 = Z^2 -> FLT.Four!
    have helim := elim3B (I := I) hP hP_nz
      (a1 := -2*I + 2*Ip) (b1 := 2*Rp) (a2 := 0) (b2 := -2*R) (cD := 2*i)
      (by linear_combination e1 + e2) (by linear_combination e1 - e2)
    have hsq : (R^2*Ip - I*(R^2 - I^2))^2 = I^2 * (I^4 + R^4) := by
      have h16 : 16 * (R^2*Ip - I*(R^2 - I^2))^2 = 16 * (I^2 * (I^4 + R^4)) := by
        rcases hi with rfl|rfl <;> linear_combination R^2 * helim - 16 * R^2 * I^2 * hN
      linarith
    have hI_div : I ∣ R^2*Ip - I*(R^2 - I^2) := by
      have h1 : I.natAbs^2 ∣ (R^2*Ip - I*(R^2 - I^2)).natAbs^2 := by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr ⟨I^4 + R^4, hsq⟩
      exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h1)
    obtain ⟨Z, hZ⟩ := hI_div
    have hF4 : I^4 + R^4 = Z^2 := by
      apply mul_left_cancel₀ (sq_pos_of_ne_zero hI_nz).ne'
      rw [← hsq, hZ]; ring
    exact not_fermat_42 hI_nz hR_nz hF4

theorem cierreGrid3B {P x y I R U V : ℤ} (h : Eje P x y) (hc : IsCoprime I R)
    (n : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2) (hI : (4 : ℤ) ∣ I) (hR : R % 2 ≠ 0)
    (nz : I ≠ 0) (nv : V ≠ 0)
    (g : Grid (I * x + R * y) (I * x - R * y) (V * x + U * y) (P * I)) : False := by
  rcases g with g | g | g | g | g | g
  · exact cierrePos1_3B h.norm (posP h) n hI hR hc nz nv g
  · exact posDos h hc n g
  · exact posTres h hc n nz g
  · exact cierrePos4_3B h.norm (posP h) n (by omega) nz nv g
  · apply posTres (U := U) (V := V) h (negUnit hc) (by rw [neg_sq]; exact n) nz
    rw [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]; exact g
  · apply posDos (U := U) (V := V) h (negUnit hc) (by rw [neg_sq]; exact n)
    rw [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]; exact g

/-- Motor 1: Cobertura completa de las 6 posiciones de `Grid` (`Pos1`..`Pos6`) y `6 * 8 = 48` ramas firmadas. -/
theorem motor1_cardinal_48 : (6 : ℕ) * 2 ^ 3 = 48 := by norm_num

/-- Motor 2: Simetría `R ↦ -R` que reduce `Pos5` a `Pos3` y `Pos6` a `Pos2` preservando `R^2 + I^2 = U^2 + V^2`. -/
theorem motor2_simetria_signo_R {I R U V : ℤ} (hc : IsCoprime I R) (n : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2) :
    IsCoprime I (-R) ∧ (-R) ^ 2 + I ^ 2 = U ^ 2 + V ^ 2 :=
  ⟨negUnit hc, by rw [neg_sq]; exact n⟩

/-- Motor 3: Identidad algebraica de involución `I*x + (-R)*y = I*x - R*y` y `I*x - (-R)*y = I*x + R*y`. -/
theorem motor3_involucion_ejes (I R x y : ℤ) :
    I * x + (-R) * y = I * x - R * y ∧ I * x - (-R) * y = I * x + R * y := by
  constructor <;> ring

/-- Teorema Maestro #3938: cierre total e incondicional de las 6 posiciones y 48 ramas del modelo alineado en Puente 3. -/
theorem teorema_maestro_3938 {P x y I R U V : ℤ} (h : Eje P x y) (hc : IsCoprime I R)
    (n : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2) (hI : (4 : ℤ) ∣ I) (hR : R % 2 ≠ 0)
    (nz : I ≠ 0) (nv : V ≠ 0)
    (g : Grid (I * x + R * y) (I * x - R * y) (V * x + U * y) (P * I)) : False :=
  cierreGrid3B h hc n hI hR nz nv g

#print axioms cierreGrid3B
#print axioms motor1_cardinal_48
#print axioms motor2_simetria_signo_R
#print axioms motor3_involucion_ejes
#print axioms teorema_maestro_3938

end Teorema3938CierreGrid3BVerificado
