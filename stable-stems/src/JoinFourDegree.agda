{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinFourDegree where

-- The left-associated join chart and its degree calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Int using (_·_)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
open import JoinDegree using (degree; product)

U₁ = S₊ 3
U₂ = J.join U₁ U₁
U₃ = J.join U₂ U₁
U₄ = J.join U₃ U₁

chart₂ : U₂ ≃ S₊ 7
chart₂ = fst (joinSphereEquiv∙ 3 3)
chart₃ : U₃ ≃ S₊ 11
chart₃ = compEquiv (JM.map-equiv chart₂ (idEquiv U₁)) (fst (joinSphereEquiv∙ 7 3))
chart : U₄ ≃ S₊ 15
chart = compEquiv (JM.map-equiv chart₃ (idEquiv U₁)) (fst (joinSphereEquiv∙ 11 3))

join-four : (U₁ → U₁) → (U₁ → U₁) → (U₁ → U₁) → (U₁ → U₁) → U₄ → U₄
join-four f g h k = J.join→ (J.join→ (J.join→ f g) h) k

quad : (U₁ → U₁) → U₄ → U₄
quad g = join-four g g g g

abstract
  factors : (e : U₄ ≃ S₊ 15) (f g h k : U₁ → U₁) →
    degree 15 (fst e ∘ join-four f g h k ∘ invEq e) ≡
      ((degree 3 f · degree 3 g) · degree 3 h) · degree 3 k
  factors e f g h k = let
    two = J.join→ f g
    three = J.join→ two h
    one = idEquiv U₁
    in product 10 2 chart₃ one e three k
      ∙ cong (_· degree 3 k) (product 6 2 chart₂ one chart₃ two h
        ∙ cong (_· degree 3 h) (product 2 2 one one chart₂ f g))

  fourth : (g : U₁ → U₁) → degree 15 (fst chart ∘ quad g ∘ invEq chart)
    ≡ ((degree 3 g · degree 3 g) · degree 3 g) · degree 3 g
  fourth g = factors chart g g g g
