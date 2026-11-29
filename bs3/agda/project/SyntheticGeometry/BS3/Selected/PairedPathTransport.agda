{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairedPathTransport where

-- Project the literal dependent transport of two endpoint calibration
-- paths.  Both projections use the standard slice-transport witness and
-- the standard transport-in-paths witness, retaining their exact choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma

module Construction {ℓD ℓA ℓB : Level}
  {D : Type ℓD} {A : Type ℓA} {B : Type ℓB}
  (f : D → A) (g : D → B) (a : A) (b : B) where

  First : D → Type ℓA
  First d = a ≡ f d
  Second : D → Type ℓB
  Second d = b ≡ g d
  Calibration : D → Type (ℓ-max ℓA ℓB)
  Calibration d = First d × Second d

  first : {d e : D} (p : d ≡ e) (c : Calibration d)
    → fst (subst Calibration p c) ≡ fst c ∙ cong f p
  first p c = sym (substCommSlice Calibration First (λ _ → fst) p c)
    ∙ substInPathsL (cong f p) (fst c)

  second : {d e : D} (p : d ≡ e) (c : Calibration d)
    → snd (subst Calibration p c) ≡ snd c ∙ cong g p
  second p c = sym (substCommSlice Calibration Second (λ _ → snd) p c)
    ∙ substInPathsL (cong g p) (snd c)

  paired : {d e : D} (p : d ≡ e) (c : Calibration d)
    → subst Calibration p c ≡ (fst c ∙ cong f p , snd c ∙ cong g p)
  paired p c i = first p c i , second p c i
