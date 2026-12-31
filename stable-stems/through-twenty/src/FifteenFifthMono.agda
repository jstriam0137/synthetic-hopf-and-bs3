{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenFifthMono where

-- Double desuspension at S¹¹ and π₂₀(S⁸)=0 force the incoming
-- boundary to vanish.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (invEq; retEq; _≃_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import FifteenSixExact using (A₅; E₅; module On)
open import SixHopfParity using (module L)
open import ZetaDescent using (onto-nine-eleven)
open import SuspensionComposition using (iterate)
import DoubleSuspensionBoundary
import TwelfthIntegral
import SixJames
open IsGroupHom
open S using (∣_∣₂)

private
  u = ∣ idfun∙ (S₊∙ 11) ∣₂
  twice = iterate 19 8 2
  open import FifthComposition using (module In)
  open In 19 TwelfthIntegral.eight using (kill)

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  open On h p using (module G; module D; lift)
  module B = DoubleSuspensionBoundary.On {X = S₊∙ 11} h
  module A = L.With h D.j (λ _ → refl) 19

  private
    abstract
      point : (v : π' 9 (S₊∙ 5)) → fst (G.A→B 8) v ≡ fst (B.δ 8) u →
        (z : π' 20 (S₊∙ 9)) → isInKer (B.δ 19) (fst twice z)
      point = S.elim (λ _ → isProp→isSet (isPropΠ (λ _ → isPropΠ λ _ → S.squash₂ _ _))) λ v t →
        S.elim (λ _ → S.isSetPathImplicit) λ g →
          cong (fst (B.δ 19)) (cong ∣_∣₂ (sym (∘∙-idˡ (suspMap 20 (suspMap 19 g)))))
          ∙ B.natural g u ∙ cong (S.map (_∘∙ g)) (sym t)
          ∙ cong ∣_∣₂ (∘∙-assoc D.j v g)
          ∙ cong (fst A.include) (kill g ∣ v ∣₂) ∙ pres1 (snd A.include)

  abstract
    zero : (x : π' 22 (S₊∙ 11)) → isInKer (B.δ 19) x
    zero x = T.rec2 (S.squash₂ _ _) (λ { (v , t) (z , r) →
      cong (fst (B.δ 19)) (sym r) ∙ point v t z }) (lift (fst (B.δ 8) u)) (onto-nine-eleven x)

    injects : isInjective E₅
    injects x r = T.rec (S.squash₂ _ _) (λ { (v , t) →
      sym (retEq chart x) ∙ cong (invEq chart) (sym t ∙ zero v ∙ sym (pres1 (snd A.include)))
        ∙ retEq chart (1π' 20) }) (B.exact 19 (fst A.include x) (A.lower x
            ∙ cong (fst (L.Source.down 19)) r ∙ pres1 (snd (L.Source.down 19))))
      where
      chart : fst A₅ ≃ π' 20 A.F.fib
      chart = fst A.include , On.upper h p

abstract
  injective : isInjective E₅
  injective x r = T.rec (S.squash₂ _ _) (λ { (h , p) → At.injects h p x r }) SixJames.extension
