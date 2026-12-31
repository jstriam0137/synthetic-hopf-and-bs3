{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryAdemComposite where

-- The composite on degree-ten integral classes has a useful
-- double suspension. It is the ordinary first operation applied
-- to twice the degree-eight cube, with no change of coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import StemSeven.LineCartan using (pointed; natural)
open import StemSeven.ReducedPower using (ThreeLaw)
open import StemSeven.ReducedPowerLoops using (step)
open import ReducedFourthPower as Fourth using (V; cube; module R)
open import HighFirstPower using (module On; W; Z)

private
  twice : (n : ℕ) {B T : Pointed₀} (g : B →∙ T) (f : coHomK-ptd (suc (suc n)) →∙ B) →
    step n (step (suc n) (g ∘∙ f)) ≡ Ω→ (Ω→ g) ∘∙ step n (step (suc n) f)
  twice n g f = cong (step n) (natural (suc n) g f) ∙ natural n (Ω→ g) (step (suc n) f)

module At (h : ThreeLaw) where
  module A = On h
  composite : coHomK-ptd 10 →∙ Z
  composite = A.power ∘∙ Fourth.operation
  first : coHomK-ptd 24 →∙ Ω (Ω Z)
  first = step 24 (step 25 (step 26 A.operation))

  private
    abstract
      integral : A.power ∘∙ R.primary ≡ step 26 A.operation
      integral = pointed _ _ λ x → cong (fst A.power) (R.raw x) ∙ A.on-integral x

      read : Ω→ (Ω→ A.power) ∘∙ R.op ≡ first
      read = cong (Ω→ (Ω→ A.power) ∘∙_) (sym R.two)
        ∙ sym (twice 24 A.power R.primary) ∙ cong (λ g → step 24 (step 25 g)) integral

  abstract
    value : (x : coHomK 8) → fst (step 8 (step 9 composite)) x ≡
      fst first (cube x +ₖ cube x)
    value x = cong (λ g → fst g x) (twice 8 A.power Fourth.operation)
      ∙ cong (fst (Ω→ (Ω→ A.power))) (Fourth.value x)
      ∙ cong (λ g → fst g (cube x +ₖ cube x)) read
