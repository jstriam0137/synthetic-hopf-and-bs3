{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.OrientedChart where

-- The orientation correction retained by the original BS3 branch:
-- switch only the two poles, and transport the full antipodal cocycle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.JoinMaps as Maps

switch-poles : (b : polar-base) → polar-sphere b ≃ polar-sphere b
switch-poles b = Maps.map-equiv (polar-swap (b .fst)) (idEquiv (polar-circle b))

switch-commutes : (b : polar-base) (x : polar-sphere b)
  → switch-poles b .fst (polar-antipode b x)
    ≡ polar-antipode b (switch-poles b .fst x)
switch-commutes b (J.inl _) = refl
switch-commutes b (J.inr _) = refl
switch-commutes b (J.push _ _ _) = refl

switch : {V : Type₀} {a : V → V} → PolarChart V a → PolarChart V a
switch c = c .fst , compEquiv (c .snd .fst) (switch-poles (c .fst)) ,
  λ x → cong (switch-poles (c .fst) .fst) (c .snd .snd x)
    ∙ switch-commutes (c .fst) (c .snd .fst .fst x)

pole-readback : {V : Type₀} {a : V → V} (c : PolarChart V a)
  (x : V) (s : c .fst .fst .fst) → c .snd .fst .fst x ≡ J.inl s
  → switch c .snd .fst .fst x ≡ J.inl (polar-swap (c .fst .fst) .fst s)
pole-readback c x s p = cong (switch-poles (c .fst) .fst) p
