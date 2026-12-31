{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineLetterColumns where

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
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFunSubtr; isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (-ₕ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import SuspensionRestriction as R
import LoopSphereClasses as L
import JamesWordClasses
import SphericalJamesCup
import JamesTripleProduct
import WordExtension
import WordClasses
import CoefficientShift as Shift

private
  letters = isConnectedFunSubtr 11 7 _ (isConnectedσ 8 {A = S₊∙ 9} (sphereConnected 9))
  high = isConnectedSubtr 3 16 (isConnectedPath 19 (sphereConnected 19) (pt (S₊∙ 19)) (pt (S₊∙ 19)))
module Domain = L.At 7 letters
module Target = L.At 16 (isConnectedFunSubtr 20 16 _ (isConnectedσ 17 {A = S₊∙ 18} (sphereConnected 18)))
open Domain public using (encode; one)
open Target public using (V; u; letter)
open R.On (S₊∙ 9) V high public

module Away (A : AbGroup ℓ-zero) where
  open Target.On A public using (away; H) renaming (first to eighteen)
  abstract
    nine : isContr (H 9)
    nine = away 0 8 8 refl
    twenty-seven : isContr (H 27)
    twenty-seven = away 1 8 8 refl

private
  module W = JamesWordClasses.At 7
  open W using (Words; linear; quadratic; cubic)
  connected : isConnected 2 Words
  connected = subst (isConnected 2) (isoToPath (equivToIso encode))
    (isConnectedSubtr 2 8 (isConnectedPath 10 (sphereConnected 10) _ _))

open SphericalJamesCup.At 7 encode one u letter public
  using (James; Agreement; compare; selected; extension)

private
  open PlusBis
  swap : {A : Type₀} (x y : coHom 9 A) → x ⌣ y ≡ -ₕ (y ⌣ x)
  swap {A} x y = gradedComm-⌣ 9 9 x y ∙ -ₕ^-OddOdd 9 9 refl refl _
    ∙ cong -ₕ_ (cong (λ p → subst (λ n → coHom n A) p (y ⌣ x))
      (isSetℕ _ _ (+'-comm 9 9) refl) ∙ transportRefl _)

  by-coordinates : {C X Y : Type₀} (f : X → Y) (u : C → X) (v : C → Y)
    → isEquiv u → isEquiv v → ((c : C) → f (u c) ≡ v c) → isEquiv f
  by-coordinates f u v eu ev square =
    rCancelIsEquiv f u (subst isEquiv (sym (funExt square)) ev) eu

  module Basis (A : AbGroup ℓ-zero) where
    nine : Coordinates 9 linear (EM∙ A 9)
    nine = WordClasses.First.linear A 8 connected linear (λ _ _ → refl)

    eighteen : Coordinates 18 quadratic (EM∙ A 18)
    eighteen = WordClasses.Step.raise A 8 7 linear quadratic (Shift.On.shift 9 7 A (cup 9 9))
      (Shift.On.shifts 9 7 A (cup 9 9)) (λ f w x → With.At.add A 17 f _ _) nine

    twenty-seven : Coordinates 27 cubic (EM∙ A 27)
    twenty-seven = WordClasses.Step.raise A 8 16 quadratic cubic (Shift.On.shift 9 16 A (cup 9 18))
      (Shift.On.shifts 9 16 A (cup 9 18)) (λ f w x → With.At.add A 26 f _ _) eighteen

    abstract
      second : Coordinates 18 (quadratic ∘ fst encode) (EM∙ A 18)
      second = transport-coordinates encode 18 quadratic (EM∙ A 18) eighteen

      third : Coordinates 27 (cubic ∘ fst encode) (EM∙ A 27)
      third = transport-coordinates encode 27 cubic (EM∙ A 27) twenty-seven

module On (h : Ω (S₊∙ 10) →∙ Ω (S₊∙ 19))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module B = Basis A
    module E = WordExtension.On 7 letters V high A
    module F = Away A
    module P = Summands V (S₊∙ 9) A 18
    module Q = Summands V (S₊∙ 9) A 27

    source : ℕ → Type₀
    source n = S.∥ (V → S₊ 9 → EM A n) ∥₂

    pure : (coHomK-ptd 18 →∙ EM∙ A 18) ≃ source 18
    pure = compEquiv (realize 18 u (EM∙ A 18) , F.eighteen)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 9 9)) F.nine))

    mixed : (coHomK-ptd 27 →∙ EM∙ A 27) ≃ source 27
    mixed = compEquiv (Shift.On.shift 9 16 A g , Shift.On.shifts 9 16 A g)
      (compEquiv (realize 18 u (S₊∙ 9 →∙ EM∙ A 27 ∙) ,
        subst (Coordinates 18 u) (sym (With.sphere A 9 18)) F.eighteen)
        (S.map Q.forget , Q.mixed F.twenty-seven))
      where
      g = cup 9 18

    abstract
      product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
        ≡ S.∣ cubic ∘ fst encode ∣₂
      product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
        ∙ cong (S.map (_∘ fst encode)) (JamesTripleProduct.At.Odd.third 7 swap)

  abstract
    eighteen : isEquiv (S.map (Extend.compare A 18 (fst h)))
    eighteen = by-coordinates (S.map (Extend.compare A 18 (fst h))) (fst pure) _
      (snd pure) B.second
      (λ f → cong S.∣_∣₂ (funExt λ w → E.Constant.constant 18 (fst f (u (fst h w))) w) ∙ cong (S.map (fst f ∘_)) p)

    twenty-seven : isEquiv (S.map (Extend.compare A 27 (fst h)))
    twenty-seven = by-coordinates (S.map (Extend.compare A 27 (fst h))) (fst mixed) _
      (snd mixed) B.third
      (λ f → cong S.∣_∣₂ (E.Product.mixed 16 (linear ∘ fst encode)
        (λ x → cong linear (one x) ∙ W.one x) (_⌣ₖ_ {n = 9} {m = 18})
        (⌣ₖ-0ₖ 9 18) f (u ∘ fst h)) ∙ cong (S.map (fst f ∘_)) product)
