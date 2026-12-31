{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BarSigmaChoice where

-- The two sources of indeterminacy in ⟨σ²,η,ν⟩ vanish:
-- π₁₆ ν = 0, and the fifth stem is trivial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Data.Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import DyadicPowers using (module Op)
open import HopfWitnesses using (η₆₀; ν₆₁)
open import BarSigmaOrder using (X; InBracket)
open import BarSigmaAxis using (sq)
open import NineteenExponent using (A; module P)
import StemSeven.EtaPre as Pre
import HigherStems.TodaNullVariation as Variation
import TodaIndeterminacy
import SixteenNuZero
import VanishingClient
import BarSigmaLive
open ST using (∣_∣₂)
open IsGroupHom

private
  module B = TodaIndeterminacy.Spheres sq η₆₀ ν₆₁ using (module K; agree)
  module V = Variation.For sq η₆₀ ν₆₁ using (independent)
  f = π'∘∙Hom 64 sq

  abstract
    independent : B.K.Independent
    independent = V.independent
      (λ u → cong ∣_∣₂ (cong (u ∘∙_) (Pre.With.to-normal ν₆₁)) ∙ SixteenNuZero.zero ∣ u ∣₂)
      (λ v → cong (fst f) (isContr→isProp (VanishingClient.fifth 53) ∣ v ∣₂ (1π' 65)) ∙ pres1 (snd f))

  chosen : B.K.Candidate
  chosen = B.K.canonical independent
    (T.map (λ { (v , m , _) → v , transport (B.agree v) m }) BarSigmaLive.survives)

σ̄ : fst X
σ̄ = fst chosen
binary : fst A
binary = fst P.binary σ̄

abstract
  member : InBracket σ̄
  member = transport (sym (B.agree σ̄)) (snd chosen)

  unique : (x : fst X) → InBracket x → x ≡ σ̄
  unique x m = cong fst (B.K.candidate-is-prop independent (x , transport (B.agree x) m) chosen)

  survives : ¬ isInKer P.binary σ̄
  survives h = T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , m , nz) →
    nz (cong (fst P.binary) (unique v m) ∙ h) }) BarSigmaLive.survives

  period : Op.twice X σ̄ ≡ Op.1g X
  period = SixteenNuZero.period σ̄ member

  read : fst P.put binary ≡ σ̄
  read = P.read σ̄ T.∣ 1 , period ∣₁
