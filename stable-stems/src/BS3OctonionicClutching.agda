{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3OctonionicClutching where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.LoopMultiplication as L
import SyntheticGeometry.BS3.OctonionicHopf as O
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar

private
  module D = Supplements.Construction Polar.agreement
  B = D.BS3∙
  e = D.sphere-to-loops
  module Product = O.Construction B e D.multiply (L.unit-left B (S₊∙ 3) e)
    (L.unit-right B (S₊∙ 3) e) (L.preserves B (S₊∙ 3) e)
    (λ x y z → sym (D.Plane.plane-associator x y z))
  module F = Hopf.Construction (S₊∙ 7) Product.octonion-product
    Product.octonion-left-unit Product.octonion-right-unit
    (isConnectedSubtr 2 6 (sphereConnected 7))

Q = S₊ 3
Space = J.join Q Q

encode : Space → S₊ 7
encode = fst (fst Product.coordinates)

-- Transport is in the family whose total-space projection is the published
-- BS³-induced Hopf map. Both suspension poles have the standard fibre S⁷.
clutch : Space → S₊ 7 → S₊ 7
clutch z = transport (λ i → D.Octonion.Family (S.merid (encode z) i))

private
  conjugate : Q → Q
  conjugate = S.suspFun S.invSusp
  negative : Q → Q
  negative x = S.invSusp (conjugate x)

  -- The second chart interchanges the two join summands.
  switch : (Q → Q) → (Q → Q) → Space → Space
  switch f g (J.inl x) = J.inr (f x)
  switch f g (J.inr y) = J.inl (g y)
  switch f g (J.push x y i) = J.push (g y) (f x) (~ i)

first-chart second-chart : Q → Space → Space
first-chart a = J.join→ (D.multiply a) (D.multiply (conjugate a))
second-chart b = switch (λ c → D.multiply c b) (λ d → D.multiply (negative d) (conjugate b))

abstract
  clutch-action : (z x : Space) → clutch z (encode x) ≡ encode (Product.Double.multiply z x)
  clutch-action z x = uaβ (F.left (encode z)) (encode x) ∙ cong encode
    (cong₂ Product.Double.multiply (retEq (fst Product.coordinates) z)
      (retEq (fst Product.coordinates) x))

private
  first-action : (a : Q) (x : Space) → Product.Double.multiply (J.inl a) x ≡ first-chart a x
  first-action a (J.inl c) = refl
  first-action a (J.inr d) = refl
  first-action a (J.push c d i) = refl

  second-action : (b : Q) (x : Space) → Product.Double.multiply (J.inr b) x ≡ second-chart b x
  second-action b (J.inl c) = refl
  second-action b (J.inr d) = refl
  second-action b (J.push c d i) = refl

abstract
  first-transport : (a : Q) (x : Space) → clutch (J.inl a) (encode x) ≡ encode (first-chart a x)
  first-transport a x = clutch-action (J.inl a) x ∙ cong encode (first-action a x)

  second-transport : (b : Q) (x : Space) → clutch (J.inr b) (encode x) ≡ encode (second-chart b x)
  second-transport b x = clutch-action (J.inr b) x ∙ cong encode (second-action b x)

  -- In particular the comparison varies along the entire join meridian.
  -- At a pair of join meridians the right edge uses the mixed diamond.
  chart-square : (a b : Q) (x : Space) →
    PathP (λ i → clutch (J.push a b i) (encode x) ≡
      encode (Product.Double.multiply (J.push a b i) x))
      (clutch-action (J.inl a) x) (clutch-action (J.inr b) x)
  chart-square a b x i = clutch-action (J.push a b i) x
