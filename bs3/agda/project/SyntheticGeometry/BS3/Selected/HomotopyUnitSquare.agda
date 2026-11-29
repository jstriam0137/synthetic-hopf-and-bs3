{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.HomotopyUnitSquare where

-- Naturality along a specified null-homotopic loop, with its exact
-- constant-coordinate square retained at the base of the contraction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

module Reading {ℓQ ℓZ} {Q : Type ℓQ} {Z : Type ℓZ}
  (f g : Q → Z) (edge : (q : Q) → f q ≡ g q)
  (v : Q) (eta : v ≡ v) (unit : refl ≡ eta) where
  a = cong (cong f) unit
  b = cong (cong g) unit
  coordinate : refl ∙ edge v ≡ edge v ∙ refl
  coordinate = Square→compPath (λ t u → edge v u)
  natural : cong f eta ∙ edge v ≡ edge v ∙ cong g eta
  natural = Square→compPath (λ t u → edge (eta t) u)
  canonical : cong f eta ∙ edge v ≡ edge v ∙ cong g eta
  canonical = cong (_∙ edge v) (sym a) ∙ coordinate ∙ cong (edge v ∙_) b

  comparison : natural ≡ canonical
  comparison = sym (compPathl-cancel (sym (cong (_∙ edge v) a)) natural)
    ∙ cong (sym (cong (_∙ edge v) a) ∙_)
      (Square→compPath (λ t u →
        Square→compPath (λ i j → edge (unit t i) j) u))
