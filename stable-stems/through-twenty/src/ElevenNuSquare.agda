{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenNuSquare where

-- The mixed Hopf construction kills [ι₁₁,ι₁₁]ν₂₁².
-- Use the ordinary suspensions for evaluating the smash and the
-- reduced ones for identifying the marked sixth-stem generator.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP)
import MixedWhiteheadSquare

private module WhiteheadElevenReduction where
  -- For q : S⁷ → S⁴, vanishing of [ι₅,ι₅] E⁵q implies
  -- vanishing of [ι₁₁,ι₁₁] (E¹⁷q) (E²⁰q). Interchanging the
  -- factors S¹⁰ and S¹³ contributes no sign.
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
  open import Cubical.HITs.Susp using (suspFun∙; suspFunComp)
  open import SuspensionSmash using (module On; even-swap)

  module For (q : S₊∙ 7 →∙ S₊∙ 4) where
    open MixedWhiteheadSquare.At 3 6 q
    module H = On h
    w : S₊∙ 26 →∙ S₊∙ 20
    w = H.rise 9 ∘∙ H.rise 12

    left = suspFun∙ (fst (H.rise 9))
    right = suspFun∙ (fst (H.rise 12))

    abstract
      evaluate : (u v : S₊ 13) → fst w (u ⌣S v) ≡ fst h u ⌣S fst h v
      evaluate u v = cong (fst (H.rise 9))
        (H.natural 12 u v ∙ even-swap 13 10 65 refl refl u (fst h v))
        ∙ H.natural 9 (fst h v) u ∙ even-swap 10 10 50 refl refl (fst h v) (fst h u)

      square : In.Empty → B.W ∘∙ (left ∘∙ right) ≡ const∙ (S₊∙ 27) (S₊∙ 11)
      square z = cong (B.W ∘∙_) (sym (ΣPathP
          (suspFunComp (fst (H.rise 9)) (fst (H.rise 12)) , rUnit refl)))
        ∙ Given.vanishes 12 84 refl refl z w evaluate

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StableStems.Vanishing using (fourth-stem)
open import LowProducts using (ν; ν·ν; module νν)
open import CayleyDicksonPointedProjection using (projection-pointed)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import SuspensionComposition using (module Along; raise)
open import JoinInterchange using (normalize-many)
open import SuspensionSmash using (module On)

import FifthComposition
open import SixteenLowerPassage using (module Eleven)
open S using (∣_∣₂)
open IsGroupHom

private
  module U = MixedWhiteheadSquare.At 3 6 projection-pointed
  module D = WhiteheadElevenReduction.For projection-pointed
W = U.B.W

private
  module A = Along 7 4
  module B = FifthComposition.In 11 (fourth-stem 2)
  i = suspFun∙ (fst (On.rise projection-pointed 3))
  post = Eleven.Current.attaching
  e = sixth-stem 13

  abstract
    mixed : T.∥ U.In.Empty ∥₁
    mixed = Iso.fun S.PathIdTrunc₀Iso (B.kill i ∣ U.A.W ∣₂)

    align : suspMap 6 projection-pointed ≡ (U.Axis.g , refl)
    align = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

    -- Compare four suspensions at a time. Expanding the composite
    -- through every meridian at once costs exponential conversion time.
    at₄ : ν 4 ≡ raise 7 4 4 (suspMap 6 projection-pointed)
    at₄ = refl
    at₈ : ν 8 ≡ raise 7 4 8 (suspMap 6 projection-pointed)
    at₈ = cong (raise 11 8 4) at₄
    at₁₂ : ν 12 ≡ raise 7 4 12 (suspMap 6 projection-pointed)
    at₁₂ = cong (raise 15 12 4) at₈
    at₁₆ : ν 16 ≡ raise 7 4 16 (suspMap 6 projection-pointed)
    at₁₆ = cong (raise 19 16 4) at₁₂
    at₁₉ : ν 19 ≡ raise 7 4 19 (suspMap 6 projection-pointed)
    at₁₉ = cong (raise 23 20 3) at₁₆

    low : A.ordinary 5 (suspMap 6 projection-pointed) ≡ U.h
    low = cong (A.ordinary 5) align
    mid : A.ordinary 10 (suspMap 6 projection-pointed) ≡ D.H.rise 4
    mid = cong (Along.ordinary 12 9 5) low
    top : A.ordinary 15 (suspMap 6 projection-pointed) ≡ D.H.rise 9
    top = cong (Along.ordinary 17 14 5) mid

    left : ν 16 ≡ D.left
    left = at₁₆ ∙ sym (normalize-many 7 4 16 (suspMap 6 projection-pointed)) ∙ cong (Along.ordinary 22 19 1) top

    right : ν 19 ≡ D.right
    right = at₁₉ ∙ sym (normalize-many 7 4 19 (suspMap 6 projection-pointed)) ∙ cong (Along.ordinary 22 19 4) top

    left-mark : νν.left 13 ≡ ν 16
    left-mark = cong (raise 19 16 4)
      (cong (raise 15 12 4) (cong (raise 10 7 5) (refl {x = ν 3})))

    right-mark : νν.right 13 ≡ ν 19
    right-mark = cong (raise 22 19 4)
      (cong (raise 18 15 4) (cong (raise 13 10 5) (refl {x = ν 6})))

abstract
  product : ∣ W ∘∙ (ν 16 ∘∙ ν 19) ∣₂ ≡ 1π' 27
  product = cong (fst post) (cong ∣_∣₂ (cong₂ _∘∙_ left right))
    ∙ T.rec (S.squash₂ _ _) (λ z → cong ∣_∣₂ (D.square z)) mixed

  zero : (x : π' 27 (S₊∙ 21)) → isInKer post x
  zero x = ℤ/2-elim
    {A = λ j → fst (fst e) j ≡ x → isInKer post x}
    (λ t → cong (fst post) (sym t ∙ pres1 (snd e)) ∙ pres1 (snd post))
    (λ t → cong (fst post) (sym t ∙ sixth-stem-at-one 13 ∙ sym (ν·ν 13)
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ left-mark right-mark)) ∙ product)
    (invEq (fst e) x) (secEq (fst e) x)
