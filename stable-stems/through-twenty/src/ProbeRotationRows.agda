{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- A loop in slot three leaves slots zero and one unread and adds
-- Sq² of the parameter to the second row.
open import SteenrodChains using (Chain; _#_; Word; shift)
open import TwentyRelativeDomain using (P; R)

module On (X : Pointed₀) (h : X →∙ K 53) where
  entry : (i : ℕ) → X →∙ K (42 + shift P i)
  entry 3 = h
  entry _ = const∙ _ _

  module A = At X
  private module B = A.Classes P 41 (λ i → ∣ entry i ∣₂) using (actual; expression; term)
  private
    module Row (u : ℕ) where
      module G = AbGroupStr (snd (H X (42 + u)))
      abstract
        drop : (i : ℕ) (w : Word) (l : Chain) → ∣ entry i ∣₂ ≡ 0ₕ∙ (42 + shift P i) →
          B.expression u ((i # w) ∷ l) ≡ B.expression u l
        drop i w l z = cong (G._+ B.expression u l)
          (cong (fst (A.project (41 + u))) (cong (A.R.Words.evaluate w)
            (cong (fst (A.R.embed (42 + shift P i))) z ∙ pres1 (snd (A.R.embed (42 + shift P i))))
            ∙ A.A.unit w) ∙ pres1 (snd (A.project (41 + u))))
          ∙ G.+IdL _

    tail : Chain
    tail = 1 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (7 ∷ []) ∷ 0 # (8 ∷ 2 ∷ []) ∷ 0 # (10 ∷ []) ∷ []

    module G = AbGroupStr (snd (H X 55))
    abstract
      first : B.term 13 (3 # (2 ∷ [])) ≡ SqRed⁺ 53 2 ∣ h ∣₂
      first = A.R.faithful 55 _ _ (B.actual 13 (3 # (2 ∷ [])) refl ∙ sym (A.R.square 53 2 ∣ h ∣₂))

      rest : B.expression 13 tail ≡ G.0g
      rest = Row.drop 13 1 (4 ∷ 2 ∷ 1 ∷ []) (1 # (7 ∷ []) ∷ 0 # (8 ∷ 2 ∷ []) ∷ 0 # (10 ∷ []) ∷ []) refl
        ∙ Row.drop 13 1 (7 ∷ []) (0 # (8 ∷ 2 ∷ []) ∷ 0 # (10 ∷ []) ∷ []) refl
        ∙ Row.drop 13 0 (8 ∷ 2 ∷ []) (0 # (10 ∷ []) ∷ []) refl
        ∙ Row.drop 13 0 (10 ∷ []) [] refl

  abstract
    row₀ : B.expression 4 (R 0) ≡ 0ₕ∙ 46
    row₀ = Row.drop 4 0 (1 ∷ []) [] refl
    row₁ : B.expression 11 (R 1) ≡ 0ₕ∙ 53
    row₁ = Row.drop 11 2 (1 ∷ []) (1 # (4 ∷ 1 ∷ []) ∷ 0 # (8 ∷ []) ∷ []) refl
      ∙ Row.drop 11 1 (4 ∷ 1 ∷ []) (0 # (8 ∷ []) ∷ []) refl ∙ Row.drop 11 0 (8 ∷ []) [] refl
    row₂ : B.expression 13 (R 2) ≡ SqRed⁺ 53 2 ∣ h ∣₂
    row₂ = cong₂ G._+_ first rest ∙ G.+IdR _
