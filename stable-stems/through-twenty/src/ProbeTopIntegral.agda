{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeTopIntegral where

-- Sq⁸ Sq⁴ x lifts integrally by the projective class and an
-- integral Bockstein. The seventh equation identifies it with a.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import TowerProbe using (P; G; p; r; x; a; b)
open import SuspendedProjectiveClass using (K)
import ProbeAdem
import ProbeTopFactor
open import ProbeTopBockstein using (module I; module E; module On)
open import ProjectiveOverlap using (clear)
import Cubical.HITs.Truncation as Tr
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import IntegralReductionFibre
import IntegralModTwoSum
open ST using (∣_∣₂)
open IsGroupHom

private module S = IntegralModTwoSum.At 62 using (reads; sum)

right : fst (H G 63)
right = SqRed⁺ 55 8 (SqRed⁺ 51 4 ∣ x ∣₂)

private
  module Q = ProbeAdem.Top G using (integral)
  module R = AbGroupStr (snd (H G 63))

  d : G →∙ K 62
  d = Sq⁺∙ 54 8 ∘∙ (Sq⁺∙ 50 4 ∘∙ (Sq⁺∙ 48 2 ∘∙ r))

  f : P →∙ K 63
  f = Sq⁺∙ 55 8 ∘∙ b

  abstract
    base : T.∥ Σ[ t ∈ (P →∙ I.Z) ] I.s ∘∙ t ≡ f ∥₁
    base = IntegralReductionFibre.At.lift 61
      (clear 43 10 _ (isConnectedKn 63) (Tr.isOfHLevelTrunc _)) f

    split : right ≡ ∣ f ∘∙ p ∣₂ R.+ SqRed⁺ 62 1 ∣ d ∣₂
    split = cong (SqRed⁺ 55 8) (cong (SqRed⁺ 51 4) ProbeTopFactor.input
        ∙ pres· (snd (SqRed⁺Hom {A = G} 51 4)) ∣ a ∘∙ p ∣₂ (SqRed⁺ 48 3 ∣ r ∣₂))
      ∙ pres· (snd (SqRed⁺Hom {A = G} 55 8)) (SqRed⁺ 51 4 ∣ a ∘∙ p ∣₂)
        (SqRed⁺ 51 4 (SqRed⁺ 48 3 ∣ r ∣₂))
      ∙ cong₂ R._+_ (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl))
        (Q.integral ∣ r ∣₂)

    realize : (t : P →∙ I.Z) → I.s ∘∙ t ≡ f →
      ∣ I.s ∘∙ S.sum (t ∘∙ p) (E.β ∘∙ d) ∣₂ ≡ right
    realize t h = S.reads (t ∘∙ p) (E.β ∘∙ d)
      ∙ cong₂ R._+_ (cong ∣_∣₂ (sym (∘∙-assoc I.s t p) ∙ cong (_∘∙ p) h))
        (On.pull G d) ∙ sym split

abstract
  exists : T.∥ Σ[ t ∈ (G →∙ I.Z) ] ∣ I.s ∘∙ t ∣₂ ≡ right ∥₁
  exists = T.map (λ { (t , h) → S.sum (t ∘∙ p) (E.β ∘∙ d) , realize t h }) base
