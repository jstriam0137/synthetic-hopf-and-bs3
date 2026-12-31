{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSigmaEta where

-- σ²η vanishes already on S¹⁶. Its E₁₅-preimage is killed by
-- double suspension, which is injective in this degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import StableStems.SeventhRange using () renaming (projection to σ)
open import SuspensionComposition using (raise)
open import SuspendedEtaChain using (η₃)
open import FifteenSpectrumSigns using (module EtaRight)
open import SpectrumCharts using (class; from-base)
open import ReadSuspensions using (on-class)
open import HopfLiftDesuspension using (suspend-composite-at)
import FifteenStablePassage as Fifteen
import MarkedSigmaSquare as Mark
import FifteenEtaSquare
import FifteenEta
import IndexedSuspensions as I
import RaisedSecond
open ST using (∣_∣₂)
open IsGroupHom

sq = σ 7 ∘∙ σ 14
module R = RaisedSecond.At 26
private
  b = raise 3 2 27 η₃
  c = raise 3 2 26 η₃
  v = (σ 6 ∘∙ σ 13) ∘∙ c
  E = suspMapπ'Hom {A = S₊∙ 15} 29
  F = suspMapπ'Hom {A = S₊∙ 16} 30
  e = from-base 15 0
  abstract
    stable : isInKer F ∣ sq ∘∙ b ∣₂
    stable = let z = fst F ∣ sq ∘∙ b ∣₂ in
      sym (retEq (fst e) z) ∙ cong (invEq (fst e))
      (cong (fst (fst e)) (cong ∣_∣₂ (suspend-composite-at 29 30 sq b))
        ∙ sym (EtaRight.evaluate (class 14 1 sq) FifteenEta.hopf (raise 29 15 1 sq) b
          (on-class 29 15 1 (from-base 14 1) sq) (on-class 3 2 27 (from-base 1 14) η₃))
        ∙ cong (λ z → EtaRight.product (fst (fst (from-base 14 1)) z) FifteenEta.hopf) Mark.marked-product
        ∙ FifteenEtaSquare.right ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _

    suspends : fst E ∣ v ∣₂ ≡ ∣ sq ∘∙ b ∣₂
    suspends = cong ∣_∣₂ (suspend-composite-at 28 29 (σ 6 ∘∙ σ 13) c
      ∙ cong (_∘∙ b) (suspend-composite-at 21 28 (σ 6) (σ 13)))

    compare : b ≡ R.a
    compare = I.Maps.unpack 30 29 b R.a (I.combine 3 2 1 26 η₃)

abstract
  zero : ∣ sq ∘∙ R.a ∣₂ ≡ 1π' 31
  zero = cong (λ z → ∣ sq ∘∙ z ∣₂) (sym compare) ∙ sym suspends
    ∙ cong (fst E) (Fifteen.injective ∣ v ∣₂ (cong (fst F) suspends ∙ stable)) ∙ pres1 (snd E)
