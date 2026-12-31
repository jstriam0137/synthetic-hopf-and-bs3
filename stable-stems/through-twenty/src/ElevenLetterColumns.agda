{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenLetterColumns where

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
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFunSubtr; isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Base using (coHomK; coHom)
open import Cubical.ZCohomology.GroupStructure using (-ₕ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import SuspensionRestriction as R
import LoopSphereClasses as L
import JamesWordClasses
import JamesTripleProduct
import WordExtension
import WordClasses
import CoefficientShift as Shift

private
  letters = isConnectedFunSubtr 13 9 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11))
  high = isConnectedSubtr 3 20 (isConnectedPath 23 (sphereConnected 23) (pt (S₊∙ 23)) (pt (S₊∙ 23)))
module Domain = L.At 9 letters
module Target = L.At 20 (isConnectedFunSubtr 24 20 _ (isConnectedσ 21 {A = S₊∙ 22} (sphereConnected 22)))
open Domain public using (encode; one)
open Target public using (V; u; letter)
open R.On (S₊∙ 11) V high public

module Away (A : AbGroup ℓ-zero) where
  open Target.On A public using (away; H) renaming (first to twenty-two)
  abstract
    eleven : isContr (H 11)
    eleven = away 0 10 10 refl
    thirty-three : isContr (H 33)
    thirty-three = away 1 10 10 refl

private
  module W = JamesWordClasses.At 9
  open W using (Words; linear; quadratic; cubic)
  connected : isConnected 2 Words
  connected = subst (isConnected 2) (isoToPath (equivToIso encode))
    (isConnectedSubtr 2 10 (isConnectedPath 12 (sphereConnected 12) _ _))

import SphericalJamesCup
open SphericalJamesCup.At 9 encode one u letter public
  using (James; Agreement; compare; selected; extension)

private
  open PlusBis
  swap : {A : Type₀} (x y : coHom 11 A) → x ⌣ y ≡ -ₕ (y ⌣ x)
  swap {A} x y = gradedComm-⌣ 11 11 x y ∙ -ₕ^-OddOdd 11 11 refl refl _
    ∙ cong -ₕ_ (cong (λ p → subst (λ n → coHom n A) p (y ⌣ x))
      (isSetℕ _ _ (+'-comm 11 11) refl) ∙ transportRefl _)

  by-coordinates : {C X Y : Type₀} (f : X → Y) (u : C → X) (v : C → Y)
    → isEquiv u → isEquiv v → ((c : C) → f (u c) ≡ v c) → isEquiv f
  by-coordinates f u v eu ev square =
    rCancelIsEquiv f u (subst isEquiv (sym (funExt square)) ev) eu

  module Basis (A : AbGroup ℓ-zero) where
    eleven : Coordinates 11 linear (EM∙ A 11)
    eleven = WordClasses.First.linear A 10 connected linear (λ _ _ → refl)

    twenty-two : Coordinates 22 quadratic (EM∙ A 22)
    twenty-two = WordClasses.Step.raise A 10 9 linear quadratic (Shift.On.shift 11 9 A (cup 11 11))
      (Shift.On.shifts 11 9 A (cup 11 11)) (λ f w x → With.At.add A 21 f _ _) eleven

    thirty-three : Coordinates 33 cubic (EM∙ A 33)
    thirty-three = WordClasses.Step.raise A 10 20 quadratic cubic (Shift.On.shift 11 20 A (cup 11 22))
      (Shift.On.shifts 11 20 A (cup 11 22)) (λ f w x → With.At.add A 32 f _ _) twenty-two

    abstract
      second : Coordinates 22 (quadratic ∘ fst encode) (EM∙ A 22)
      second = transport-coordinates encode 22 quadratic (EM∙ A 22) twenty-two

      third : Coordinates 33 (cubic ∘ fst encode) (EM∙ A 33)
      third = transport-coordinates encode 33 cubic (EM∙ A 33) thirty-three

module On (h : Ω (S₊∙ 12) →∙ Ω (S₊∙ 23))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module B = Basis A
    module E = WordExtension.On 9 letters V high A
    module F = Away A
    module P = Summands V (S₊∙ 11) A 22
    module Q = Summands V (S₊∙ 11) A 33

    source : ℕ → Type₀
    source n = S.∥ (V → S₊ 11 → EM A n) ∥₂

    pure : (coHomK-ptd 22 →∙ EM∙ A 22) ≃ source 22
    pure = compEquiv (realize 22 u (EM∙ A 22) , F.twenty-two)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 11 11)) F.eleven))

    mixed : (coHomK-ptd 33 →∙ EM∙ A 33) ≃ source 33
    mixed = compEquiv (Shift.On.shift 11 20 A g , Shift.On.shifts 11 20 A g)
      (compEquiv (realize 22 u (S₊∙ 11 →∙ EM∙ A 33 ∙) ,
        subst (Coordinates 22 u) (sym (With.sphere A 11 22)) F.twenty-two)
        (S.map Q.forget , Q.mixed F.thirty-three))
      where
      g = cup 11 22

    abstract
      product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
        ≡ S.∣ cubic ∘ fst encode ∣₂
      product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
        ∙ cong (S.map (_∘ fst encode)) (JamesTripleProduct.At.Odd.third 9 swap)

  abstract
    twenty-two : isEquiv (S.map (Extend.compare A 22 (fst h)))
    twenty-two = by-coordinates (S.map (Extend.compare A 22 (fst h))) (fst pure) _
      (snd pure) B.second
      (λ f → cong S.∣_∣₂ (funExt λ w → E.Constant.constant 22 (fst f (u (fst h w))) w) ∙ cong (S.map (fst f ∘_)) p)

    thirty-three : isEquiv (S.map (Extend.compare A 33 (fst h)))
    thirty-three = by-coordinates (S.map (Extend.compare A 33 (fst h))) (fst mixed) _
      (snd mixed) B.third
      (λ f → cong S.∣_∣₂ (E.Product.mixed 20 (linear ∘ fst encode)
        (λ x → cong linear (one x) ∙ W.one x) (_⌣ₖ_ {n = 11} {m = 22})
        (⌣ₖ-0ₖ 11 22) f (u ∘ fst h)) ∙ cong (S.map (fst f ∘_)) product)
