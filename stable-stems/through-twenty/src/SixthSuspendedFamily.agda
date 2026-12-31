{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthSuspendedFamily where

-- With injectivity at S⁵ the two lower axes survive and the
-- remaining axes are Eζ′ and σ′μ₁₄. Both disappear at S⁹.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
open import SixteenSixExact using (A₅; A₆; Y; H; E₅)
open import SixteenSixDouble using (E₆)
open import SixteenSixExponent using (Previous; A₇; Up; c)
open import SixteenSixTrace using (module W; attach)
open import SevenRestriction using (u; one)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import ElevenStability using (eleven)
import SixteenSixExact as Low
import SixteenSixKernel as K
import SixteenSixHalf as Half
import SixJames
import ElevenComplete
import BinaryCancellationFactor
import CyclicOrder504
import ProjectedBinarySplit
import BinarySuspensionImage
open IsGroupHom

open import SuspensionComposition using (iterate)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
E² = iterate 22 6 2
E³ = compGroupHom E₆ E²
Family = GroupHom (C 2 ⊕ A₅) A₇
Data : Family → Type₀
Data f = isInjective f
  × ((y : fst (C 2 ⊕ A₅)) → isInIm E₆ (fst f y))
  × ((x : fst A₆) → isInIm f (fst E₆ x))
  × isInKer E² (fst f ((1 , tt) , 1π' 21))
  × ((a : fst A₅) → fst f ((0 , tt) , a) ≡ fst Up a)

module At (exp : Previous) where
  private module A = GroupStr (snd A₆)
  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    private
      module N = Low.On h p using (annihilate; exact)
      module R = BinaryCancellationFactor.At c attach 252 63 (inverse 2 63 1 31 refl)
        (SixteenSixExponent.exponent exp) (Half.half W.w) using (cancel)

    abstract
      even : (x : fst A₆) → isInKer E₆ x → Period 252 Y (fst (H h) x)
      even x t = send {n = 252} (H h) x (R.cancel x (K.At.image exp x t))

    module Along (e : GroupEquiv (C 504) Y) (s : GroupHom Y A₆)
      (r : (y : fst Y) → fst (H h) (fst s y) ≡ y)
      (d : (y : fst Y) → isInKer E³ (fst s y))
      (bound : (x : fst A₇) → Period 2 A₇ x) where
      module B = BinarySuspensionImage.At (π'-comm 21 {A = S₊∙ 7}) 251 e E₅ (H h)
        N.exact N.annihilate s r E₆ (λ x → bound (fst E₆ x))
      module Detect = B.Detect (CyclicOrder504.At.full e) even
      abstract
        data-of : isInjective E₅ → Data B.pair
        data-of mono = Detect.injective (K.At.mono exp mono) , B.lift , B.image ,
          (cong (fst E²) B.one ∙ d B.K.generator) , B.at-zero

    abstract
      obtain : isInjective E₅ → ((x : fst A₇) → Period 2 A₇ x) →
        (s : GroupHom Y A₆) → ((y : fst Y) → fst (H h) (fst s y) ≡ y) →
        ((y : fst Y) → isInKer E³ (fst s y)) →
        T.∥ Σ[ f ∈ Family ] Data f ∥₁
      obtain mono b s r d = T.map (λ e → Along.B.pair e s r d b , Along.data-of e s r d b mono)
        (ElevenComplete.Along.cyclic (invGroupEquiv eleven))
