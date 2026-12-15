{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixColumns where

-- With odd-dimensional letters the mixed integral coefficient is one.
-- Consequently neither column needs a restriction on the coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
open import DividedCoordinates using (cup)
open import FiveColumns using (module Summands)
open import SixRestriction using (U; V; encode; u; module Extend)
open import SixColumnsWords using (linear; quadratic; cubic)
import SixRestriction as R
import SixColumnsTest as Test
import SixColumnsProduct as Product
import SixColumnsExtension as M
import WordClasses
import CoefficientShift as Shift

private
  by-coordinates : {C X Y : Type₀} (f : X → Y) (u : C → X) (v : C → Y)
    → isEquiv u → isEquiv v → ((c : C) → f (u c) ≡ v c) → isEquiv f
  by-coordinates f u v eu ev square =
    rCancelIsEquiv f u (subst isEquiv (sym (funExt square)) ev) eu

  module Basis (A : AbGroup ℓ-zero) where
    five : Coordinates 5 linear (EM∙ A 5)
    five = WordClasses.First.linear A 4 Test.connected linear (λ _ _ → refl)

    ten : Coordinates 10 quadratic (EM∙ A 10)
    ten = WordClasses.Step.raise A 4 3 linear quadratic (Shift.On.shift 5 3 A (cup 5 5))
      (Shift.On.shifts 5 3 A (cup 5 5)) (λ f w x → With.At.add A 9 f _ _) five

    fifteen : Coordinates 15 cubic (EM∙ A 15)
    fifteen = WordClasses.Step.raise A 4 8 quadratic cubic (Shift.On.shift 5 8 A (cup 5 10))
      (Shift.On.shifts 5 8 A (cup 5 10)) (λ f w x → With.At.add A 14 f _ _) ten

    abstract
      second : Coordinates 10 (quadratic ∘ fst encode) (EM∙ A 10)
      second = transport-coordinates encode 10 quadratic (EM∙ A 10) ten

      third : Coordinates 15 (cubic ∘ fst encode) (EM∙ A 15)
      third = transport-coordinates encode 15 cubic (EM∙ A 15) fifteen

module On (h : Ω (S₊∙ 6) →∙ Ω (S₊∙ 11))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module B = Basis A
    module E = M.On A
    module F = R.On A
    module P = Summands V (S₊∙ 5) A 10
    module Q = Summands V (S₊∙ 5) A 15

    source : ℕ → Type₀
    source n = S.∥ (V → S₊ 5 → EM A n) ∥₂

    pure : (coHomK-ptd 10 →∙ EM∙ A 10) ≃ source 10
    pure = compEquiv (realize 10 u (EM∙ A 10) , F.ten)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 5 5)) F.five))

    mixed : (coHomK-ptd 15 →∙ EM∙ A 15) ≃ source 15
    mixed = compEquiv (Shift.On.shift 5 8 A g , Shift.On.shifts 5 8 A g)
      (compEquiv (realize 10 u (S₊∙ 5 →∙ EM∙ A 15 ∙) ,
        subst (Coordinates 10 u) (sym (With.sphere A 5 10)) F.ten)
        (S.map Q.forget , Q.mixed F.fifteen))
      where
      g = cup 5 10

    abstract
      product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
        ≡ S.∣ cubic ∘ fst encode ∣₂
      product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
        ∙ cong (S.map (_∘ fst encode)) Product.mixed

  abstract
    ten : isEquiv (S.map (Extend.compare A 10 (fst h)))
    ten = by-coordinates (S.map (Extend.compare A 10 (fst h))) (fst pure) _
      (snd pure) B.second
      (λ f → cong S.∣_∣₂ (E.Constant.pure 10 (fst h) (fst f ∘ u)) ∙ cong (S.map (fst f ∘_)) p)

    fifteen : isEquiv (S.map (Extend.compare A 15 (fst h)))
    fifteen = by-coordinates (S.map (Extend.compare A 15 (fst h))) (fst mixed) _
      (snd mixed) B.third
      (λ f → cong S.∣_∣₂ (E.Product.mixed f (fst h) u) ∙ cong (S.map (fst f ∘_)) product)
