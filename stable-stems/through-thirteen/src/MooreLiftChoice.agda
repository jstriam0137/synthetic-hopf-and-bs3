{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreLiftChoice where

-- The fibre of the collapse over the involution has one redundant bit.
-- The other bit is precisely the choice of a complement on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_; ≡-×)
open import Cubical.Data.Empty using (isProp⊥)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import MuClassification using (C₂; Candidate; exists; with-representative; module Charts)
open import NineDetector using (Choice; module Complements)
open import NineClassification using (module Shear)
open import NinthStemCandidate using (module Bracket)
open import MooreEta
open import MooreEtaIso using (equivalence; member; realize)
import MooreToda
import NineSplitting as S
import MuProduct as P
import ElevenOrderEight
import ElevenToNine as Row
import NineQuotient as L
import NineKernel as K
import HopfCoordinates as Q
import SixClassification as Six
import FiveClassification as Five
import SevenFibre
import SevenLiftDeath

Lifts = Σ[ x ∈ fst H ] fst top x ≡ mark

inhabited : T.∥ Lifts ∥₁
inhabited = T.map (λ q → ∣ C.coextension q ∣₂ , projects q) last

split = compGroupEquiv equivalence (invGroupEquiv S.stable)
private
  e = fst split
  f = fst S.stable

choice : Lifts → Choice
choice (x , h) = Row.select (fst e x) (λ p → ElevenOrderEight.nonzero
  (P.μη²-member (fst eta x) (member x h)
    ∙ cong (fst P.by-η²) (sym (secEq f (fst eta x))) ∙ p))

coordinates : Lifts → fst C₂ × Choice
coordinates a = fst (fst e (fst a)) , choice a

module At (c : Candidate) where
  low = fst (with-representative c)
  chart = Charts.twelve-three low
  abstract
    compare : (v : fst Six.P) →
      fst (fst (L.at-eleven c)) v ≡ fst f (fst v , fst (fst chart) (snd v))
    compare (x , y) = L.survived c (x , y)
      ∙ cong (fst K.stable) (Q.from-six c (x , y) ∙
        cong (λ z → fst SevenLiftDeath.upper (fst SevenFibre.E₆ z))
          (cong (fst (fst Six.suspension)) (cong (fst (fst Five.suspension))
            (Charts.quaternionic low x y))))

    bracket : (x : fst C₂) (y : Choice) → Bracket.Member (fst f (x , fst y))
    bracket x y = subst Bracket.Member
      (cong (fst (fst (L.at-eleven c))) (Shear.back v) ∙ compare v
        ∙ cong (λ (p : Choice) → fst f (x , fst p)) (secEq a y))
      (transport (sym (MooreToda.Chart.coordinates c (Shear.shear v))) refl)
      where
      a : fst C₂ ≃ Choice
      a = Complements.enumerate low
      v : fst Six.P
      v = x , invEq a y , (1 , tt)

private
  abstract
    projects-back : (x : fst C₂) (y : Choice) → fst top (invEq e (x , fst y)) ≡ mark
    projects-back x y = T.rec (ST.squash₂ _ _) (λ c →
      T.rec (ST.squash₂ _ _) (λ { (v , p , q) →
        cong (fst top) (cong (invEq (fst equivalence)) (sym q)
          ∙ retEq (fst equivalence) v) ∙ p })
        (realize _ (At.bracket c x y))) exists

restore : fst C₂ × Choice → Lifts
restore (x , y) = invEq e (x , fst y) , projects-back x y

fibre : Lifts ≃ (fst C₂ × Choice)
fibre = isoToEquiv (iso coordinates restore
  (λ { (x , y) → let p = secEq e (x , fst y) in
    ≡-× (cong fst p) (Σ≡Prop (λ _ → isProp× (isPropΠ λ _ → isProp⊥)
      (isPropΠ λ _ → isProp⊥)) (cong snd p)) })
  (λ v → Σ≡Prop (λ _ → ST.squash₂ _ _) (retEq e (fst v))))
