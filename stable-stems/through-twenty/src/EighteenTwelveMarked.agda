{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveMarked where

-- The marked chart on S¹¹ chooses preimages of doubles on S¹³.
-- Adjust those preimages using the detected long axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; secEq)
open import Cubical.Data.Fin using (Fin; factorEquiv; discreteFin; fone; fzero)
open import Cubical.Data.Sigma using (discreteΣ; ≃-×; _×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (C; _⊕_)
open import HigherBinary using (module Stem18)
open import EighteenBinaryBounds using (A; c; twelve)
open import EighteenTwelveDouble using (A₁₂; A₁₃; E₁₁; E₁₂; H₁₂; module J)
open import EighteenTwelveJoint using (joint; m; zero; cases)
open import EighteenTwelvePrimitive public using (gamma; length; large; link; image-long; order; exact; midpoint)
open import EighteenElevenLambda using (Marked)
open import OrderedInvolutions using (choose)
import EighteenElevenMarked as Low
import EighteenLambdaHopf as James
import EighteenTwelveEta as Eta
import EighteenTwelveLast as Last
import EighteenTwelveBinary as Bin
import EighteenTwelveIntegral as All
import EighteenRimIntegral as High
import EighteenRimMarked as Rim
import CyclicKernelCoordinates as Coordinates
import DyadicSummand

private
  e : GroupEquiv (Coordinates.K ⊕ Stem18.L) A₁₃
  e = compGroupEquiv (DyadicSummand.associate {C 8} {C 8 ⊕ C 2} {Stem18.L}) Rim.on₁₃

  abstract
    dec : Discrete (fst A₁₃)
    dec = EquivPresDiscrete (fst High.thirty-one-thirteen)
      (discreteΣ discreteFin (λ _ → discreteΣ discreteFin (λ _ → discreteFin)))

    descend : (a : fst A₁₃) →
      T.∥ Σ[ u ∈ fst A₁₂ ] isInKer H₁₂ u × (fst E₁₂ u ≡ pos 2 ℤ[ A₁₃ ]· a) ∥₁
    descend a = T.map (λ { (v , t) → fst E₁₁ v , J.suspends v , t }) (Eta.descend a)

  module Axis = Coordinates.At {A₁₂} {A₁₃} {J.Z} {Stem18.L}
    (c 12) (c 13) E₁₂ H₁₂ joint m zero cases descend Stem18.odd e
    Last.r Last.w Last.two Last.last gamma 5
    order length large

module With (witness : Marked) where
  private
    source : Fin 64 ≃ fst (A 11)
    source = compEquiv (invEquiv (factorEquiv {2} {32})) (compEquiv
      (≃-× (idEquiv _) (invEquiv (factorEquiv {4} {8}))) (fst (Low.With.twenty-nine-eleven witness)))

    abstract
      choose-preimage : (a : fst A₁₃) →
        Σ[ u ∈ fst A₁₂ ] isInKer H₁₂ u × (fst E₁₂ u ≡ pos 2 ℤ[ A₁₃ ]· a)
      choose-preimage a =
        let p = pos 2 ℤ[ A₁₃ ]· a
            g = fst Eta.double
            i , h = choose (λ j → g (fst source j) ≡ p) (λ j → dec (g (fst source j)) p)
              (T.map (λ { (x , q) → invEq source x , cong g (secEq source x) ∙ q }) (Eta.descend a))
        in fst E₁₁ (fst source i) , J.suspends (fst source i) , h

  binary : GroupEquiv Bin.Model Bin.Binary
  binary = Axis.chosen choose-preimage (twelve 5)

  thirty-twelve : GroupEquiv All.Model A₁₂
  thirty-twelve = All.chart binary

  abstract
    on-thirty-two : fst (fst (fst binary) (fzero , fzero , fzero , fone)) ≡ gamma
    on-thirty-two = Axis.long-axis choose-preimage (twelve 5)

    integral-long : fst (fst thirty-twelve) ((fzero , fzero , fzero , fone) , fzero) ≡ gamma
    integral-long = cong₂ (GroupStr._·_ (snd A₁₂)) on-thirty-two
      (cong fst (IsGroupHom.pres1 (snd All.odd))) ∙ GroupStr.·IdR (snd A₁₂) gamma

    integral-odd : fst (fst thirty-twelve) ((fzero , fzero , fzero , fzero) , fone)
      ≡ fst (fst (fst All.odd) fone)
    integral-odd = cong₂ (GroupStr._·_ (snd A₁₂))
      (cong fst (IsGroupHom.pres1 (snd binary))) refl ∙ GroupStr.·IdL (snd A₁₂) _

module Chart = With James.marked
open Chart public using (binary; thirty-twelve; on-thirty-two; integral-long; integral-odd)
