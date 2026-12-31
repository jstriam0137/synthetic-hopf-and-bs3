{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSixDouble where

-- A class of Hopf invariant two on S⁶ splits H₆ after doubling.
-- Every input in π₂₂(S¹¹) is suspended, so the unstable right
-- composition formula suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SixHopfParity using (I₁₁; id₁₁; module L; module At)
open import SixteenSixExact using (Y; H)
open import ElevenHighKernel using (E₁₀)
open import ZetaDescent using (onto-ten)
open import StableStems.Vanishing using (fifth-stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import LowProducts using (η)
import UnstableClient
import StemSeven.EtaPre as Pre
import SixJames
open S using (∣_∣₂)

E₆ = suspMapπ'Hom {A = S₊∙ 6} 21

module Section (w : S₊∙ 11 →∙ S₊∙ 6) where
  s = π'∘∙Hom 21 w
  abstract
    zero : ∣ suspMap 10 w ∣₂ ≡ 1π' 12
    zero = isContr→isProp (fifth-stem 0) _ _

    kill-η : ∣ w ∘∙ η 8 ∣₂ ≡ 1π' 12
    kill-η = UnstableClient.Six.twelve-mono _
      (cong ∣_∣₂ (suspend-composite-at 10 11 w (η 8))
      ∙ cong (S.map (_∘∙ η 9)) zero
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl))

    killed : (x : fst Y) → isInKer E₆ (fst s x)
    killed = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong ∣_∣₂ (suspend-composite-at 10 21 w u)
      ∙ cong (S.map (_∘∙ suspMap 21 u)) zero
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  module With (w : S₊∙ 11 →∙ S₊∙ 6)
    (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
      open Section w public
      Test : fst Y → Type₀
      Test y = fst (H h) (fst s y) ≡ pos 2 ℤ[ Y ]· y

      abstract
        suspended : (x : π' 21 (S₊∙ 10)) → Test (fst E₁₀ x)
        suspended = S.elim (λ _ → S.isSetPathImplicit) λ u →
          let f = Pre.With.At.by u (S₊∙ 11)
          in L.Right.natural 20 9 u h ∣ w ∣₂
            ∙ cong (fst f) q ∙ homPresℤ· f id₁₁ (pos 2)
            ∙ cong (pos 2 ℤ[ Y ]·_) (cong ∣_∣₂ (∘∙-idˡ (suspMap 20 u)))

        full : (y : fst Y) → Test y
        full y = T.rec (S.squash₂ _ _) (λ { (v , t) → subst Test t (suspended v) }) (onto-ten y)

  Double = T.∥ Σ[ w ∈ (S₊∙ 11 →∙ S₊∙ 6) ] fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁ ∥₁

  abstract
    exists : Double
    exists = T.rec T.squash₁ (λ { (x , q) → step x q }) (At.twice h p)
      where
      step : (x : π' 11 (S₊∙ 6)) → fst (L.H h 9) x ≡ pos 2 ℤ[ I₁₁ ]· id₁₁ → Double
      step = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ w t → T.∣ w , t ∣₁
