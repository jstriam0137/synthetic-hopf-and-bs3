{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanHigher where

-- The higher operation on a product of a degree-six sphere
-- class with a degree-two class is fixed by the initial cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import StemSeven.PowerCoefficients
open import StemSeven.TenCoefficient using (T₆; module D₆; module D₇; module D₈)
open import StemSeven.ReducedPower using (ThreeLaw; module With)
open import StemSeven.ReducedPowerLoops using (step)
open import StemSeven.CubeReduction using (Y; op)
open import StemSeven.LineCartan using (pointed; twocube; down; natural; inject)
import StemSeven.ReducedPowerLoops as R
import StemSeven.SphericalCartan as S
import StemSeven.HigherPower as H

private
  three : (n : ℕ) {T : Pointed₀} → (coHomK-ptd (suc (suc (suc n))) →∙ T) →
     coHomK-ptd n →∙ Ω (Ω (Ω T))
  three n f = step n (step (suc n) (step (suc (suc n)) f))

  raise₆ = Ω→ (Ω→ (Ω→ raise₉))

  abstract
    descend : (n : ℕ) (f : coHomK-ptd (suc (suc (suc n))) →∙ Y) →
      three n (raise₉ ∘∙ f) ≡ raise₆ ∘∙ three n f
    descend n f = cong (step n) (cong (step (suc n)) (natural (suc (suc n)) raise₉ f)
      ∙ natural (suc n) (Ω→ raise₉) (step (suc (suc n)) f))
      ∙ natural n (Ω→ (Ω→ raise₉)) (step (suc n) (step (suc (suc n)) f))

    six : three 6 D₉.op ≡ D₆.op
    six = cong (step 6) (cong (step 7) (sym (pointed D₈.op (step 8 D₉.op) D₈.loop))
      ∙ sym (pointed D₇.op (step 7 D₈.op) D₇.loop))
      ∙ sym (pointed D₆.op (step 6 D₇.op) D₆.loop)

    nine : three 9 D₁₂.op ≡ D₉.op
    nine = cong (step 9) (cong (step 10) (sym (pointed D₁₁.op (step 11 D₁₂.op) D₁₁.loop))
      ∙ sym (pointed D₁₀.op (step 10 D₁₁.op) D₁₀.loop))
      ∙ sym (pointed D₉.op (step 9 D₁₀.op) D₉.loop)

    agree : raise₆ ∘∙ op ≡ D₆.op
    agree = cong (raise₆ ∘∙_) (sym down) ∙ sym (descend 6 inject)
      ∙ cong (three 6) (pointed (raise₉ ∘∙ inject) D₉.op (λ _ → refl)) ∙ six

    reduction : S.iterate 5 5 T₁₂ D₁₂.op ≡ D₆.op
    reduction = cong (three 6) nine ∙ six

module On (h : ThreeLaw) where
  open H.On h
  private
    abstract
      fifth : three 5 p₈ ≡ p₅
      fifth = cong (step 5) (cong (step 6) (pointed (step 7 p₈) p₇ at-seven)
        ∙ pointed (step 6 p₇) p₆ at-six) ∙ pointed (step 5 p₆) p₅ at-five

      low : S.iterate 5 1 T₁₂ p₈ ≡ raise₆ ∘∙ three 2 (With.p₅ h)
      low = cong (three 2) fifth ∙ descend 2 (With.p₅ h)

      value : (v : coHomK 2) →
        fst (S.iterate 5 1 T₁₂ p₈) v ≡ fst (S.iterate 5 5 T₁₂ D₁₂.op) (twocube v)
      value v = cong (λ f → fst f v) low ∙ cong (fst raise₆) (R.On.value h v)
        ∙ cong (λ f → fst f (twocube v)) (agree ∙ sym reduction)

  abstract
    sphere : (a : S₊ 6) (v : coHomK 2) → fst p₈ (S.cup 5 1 a v)
      ≡ fst D₁₂.op (S.cup 5 5 a (twocube v))
    sphere a v = S.compare 5 1 5 T₁₂ p₈ D₁₂.op v (twocube v) (value v) a
