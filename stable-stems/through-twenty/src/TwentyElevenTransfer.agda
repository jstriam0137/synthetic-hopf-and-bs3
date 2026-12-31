{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyElevenTransfer where

-- On S¹¹ the integral James comparison suffices. The incoming
-- Whitehead map vanishes because it factors through three times
-- the thirteenth stem. H₁₂ detects all three bits of the ninth stem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq; compEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Data.Nat using (suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (module StableRight; ν)
open import StemThree.FiniteFamilyBound using (isPropBound)
open import BoundedSuspension using (Bounded)
open import RelativeMultiple using (Killed)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper; Image)
open import BinaryDescent using (module Step)
open import PeriodCharts using (along; both; period)
open import FiniteKernelLift using (chart)
open import ChosenCharts using (C; K; module All)
open import RimProjection using (complete)
open import OddSphereFiniteness using (module Odd)
open import ElevenLetterFibre using (James; Agreement; extension; module L)
open import TwentyRimBound using (A; c)
open import TwentyTwelveColumn using (twelve)
import ElevenLetterFibre
import BinaryExpansion
import CyclicKernelMultiple
import AdjointWhiteheadImage
import TenthDetection
import ThirteenComplete
import NullHopf
import NineteenElevenColumn
import StableTripleSuspension
open IsGroupHom
open ST using (∣_∣₂)

module J = AdjointWhiteheadImage.At 9
E₁₁ = suspMapπ'Hom {A = S₊∙ 11} 30
P₁₁ = π'∘∙Hom 30 J.W.w
module R = Step (c 11) (c 12) E₁₁
private
  nine = All.nine complete 12
  keys = compEquiv (≃-× (idEquiv _) (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {2})))) (fst nine)
  family = chart 2 4 keys

  abstract
    square : Killed 2 (Stem.G 9 12)
    square = along 2 nine (both {C 2} {K} 2 (period 1 1) (both 2 (period 1 1) (period 1 1)))

module On (h : James) (a : Agreement h) where
  open ElevenLetterFibre.On h a using (module G; j; module RangeOf)
  private
    lo : _ ≃ _
    lo = fst (G.A→B 20) , RangeOf.comparison 19 20 refl
    hi : _ ≃ _
    hi = fst (G.A→B 30) , RangeOf.comparison 29 10 refl

    abstract
      low : isSurjective (G.A→B 20)
      low y = T.∣ invEq lo y , secEq lo y ∣₁
      mono : isMono (G.A→B 30)
      mono {x} {y} q = sym (retEq hi x) ∙ cong (invEq hi) q ∙ retEq hi y

  module U = J.On h j (λ _ → refl) low
  module Before = U.Degree 28 (StableTripleSuspension.At.onto 9 9)
  module Current = U.Degree 29 (StableTripleSuspension.At.onto 10 8)
  module Exact = L.Degree h j (λ _ → refl) 30 (RangeOf.comparison 29 10 refl)
  H₁₂ = L.H h 30
  open Current.H public using (annihilate)

  abstract
    onto : isSurjective H₁₂
    onto = Before.onto-H NineteenElevenColumn.zero

    bounded : Bounded (A 12)
    bounded = T.map (λ { (n , t) → _ ,
      CyclicKernelMultiple.extension E₁₁ H₁₂ Exact.exact (suc n) 2 t square }) (Odd.bounded 4 19)

    preimage : (x : fst (A 11)) → isInKer E₁₁ x → isInIm P₁₁ x
    preimage x q = T.map (λ { (v , t) → v , mono t }) (Current.kernel x q)

    image : Image 32 (c 11) E₁₁
    image = R.detect H₁₂ annihilate onto bounded 7 32 1 twelve family (λ i → square _)

  module Hopf = BinaryExpansion.Across (c 11) (c 12) E₁₁ H₁₂ annihilate onto bounded
    8 1 family (λ i → square _)

abstract
  zero : (x : fst (Stem.G 10 9)) → isInKer P₁₁ x
  zero = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    let pre = StableRight.precompose 10 9 g (S₊∙ 11)
        post = π'∘∙Hom 30 (σ 2)
        z = ∣ ν 13 ∘∙ g ∣₂
        p = cong (fst pre) NullHopf.at-eleven ∙ cong ∣_∣₂ (∘∙-assoc (σ 2) (ν 13) g)
    in cong (fst pre) (sym TenthDetection.Whitehead.eleven)
      ∙ homPresℤ· pre NullHopf.s₁₁ (pos 3)
      ∙ cong (pos 3 ℤ[ A 11 ]·_) p ∙ sym (homPresℤ· post z (pos 3))
      ∙ cong (fst post) (Chart.period 2 _ (ThirteenComplete.stable 3) z)
      ∙ pres1 (snd post)

  injective : isInjective E₁₁
  injective x q = T.rec (ST.squash₂ _ _) (λ { (h , p) →
    T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
      (On.preimage h p x q) }) extension

  eleven : Upper {A 11} 32 (c 11)
  eleven r = T.rec (isPropBound _ _) (λ { (h , p) → R.inject injective 32 (On.image h p) r }) extension

  twelve-low : Lower {A 11} 32 (c 11) → Lower {A 12} 256 (c 12)
  twelve-low b = T.rec T.squash₁ (λ { (h , p) →
    On.Hopf.embed h p 32 injective (isFinSet→Discrete (Odd.finite 4 19)) b }) extension
