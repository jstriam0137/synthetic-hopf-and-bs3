{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProjectiveAxisSupport where

-- Remove the zero columns before expanding the Cartan formulas.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import AdamsTerms using (module At)
open import SteenrodChains using (Chain; _#_; Word; shift)
open import StableProfiles using (P2)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

trim : Chain → Chain
trim [] = []
trim ((3 # w) ∷ ts) = (3 # w) ∷ trim ts
trim ((4 # w) ∷ ts) = (4 # w) ∷ trim ts
trim ((6 # w) ∷ ts) = (6 # w) ∷ trim ts
trim ((7 # w) ∷ ts) = (7 # w) ∷ trim ts
trim ((8 # w) ∷ ts) = (8 # w) ∷ trim ts
trim (_ ∷ ts) = trim ts

module On (U : Pointed₀) (x v : U →∙ K 51) (w : U →∙ K 61) where
  z : U →∙ K 60
  z = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 51 3 ∘∙ x)

  entry : (i : ℕ) → U →∙ K (43 + shift P2 i)
  entry 3 = x
  entry 4 = Sq⁺∙ 51 1 ∘∙ v
  entry 6 = Sq⁺∙ 51 8 ∘∙ v
  entry 7 = z
  entry 8 = w
  entry _ = const∙ _ _

  module A = At U
  module G = AbGroupStr (snd A.V)
  module C = A.Classes P2 42 (λ i → ∣ entry i ∣₂)
  open C.Full using (read; term)

  private
    drop : (i : ℕ) (w : Word) (t : Chain) → ∣ entry i ∣₂ ≡ 0ₕ∙ (43 + shift P2 i) →
      read ((i # w) ∷ t) ≡ read t
    drop i w t p =
      cong (G._+ read t) (cong (A.R.Words.evaluate w)
        (cong (fst (A.R.embed (43 + shift P2 i))) p ∙ pres1 (snd (A.R.embed (43 + shift P2 i))))
        ∙ A.A.unit w) ∙ G.+IdL _

    step : (i : ℕ) (w : Word) (t : Chain) → read ((i # w) ∷ trim t) ≡ read (trim ((i # w) ∷ t))
    step 0 u t = drop 0 u (trim t) refl
    step 1 u t = drop 1 u (trim t) refl
    step 2 u t = drop 2 u (trim t) refl
    step 3 u t = refl
    step 4 u t = refl
    step 5 u t = drop 5 u (trim t) refl
    step 6 u t = refl
    step 7 u t = refl
    step 8 u t = refl
    step (suc (suc (suc (suc (suc (suc (suc (suc (suc n))))))))) u t = drop (suc (suc (suc (suc (suc (suc (suc (suc (suc n))))))))) u (trim t) refl

  abstract
    cut : (r : Chain) → read r ≡ read (trim r)
    cut [] = refl
    cut ((i # w) ∷ t) = cong (term (i # w) G.+_) (cut t) ∙ step i w t
