{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.JoinMeridianCharts where

-- Complete observations of the two outer poles and every meridian of
-- Join Bool Q classify maps to any untruncated target.  Their fibers
-- contain the whole endpoint and meridian paths, not only point values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.JoinSuspensionCoordinate as Coordinate
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges

private variable ℓQ ℓY ℓZ : Level

module Source (Q : Type ℓQ) where
  Carrier = J.join Bool Q
  arc : Q → J.inl true ≡ J.inl {B = Q} false
  arc q = J.push true q ∙ sym (J.push false q)

  private
    sigma : S.Susp Q → Carrier
    sigma S.north = J.inl true
    sigma S.south = J.inl false
    sigma (S.merid q i) = arc q i
    collapse = Coordinate.Coordinate.collapse Q
    edge : (q : Q) → cong collapse (arc q) ≡ S.merid q
    edge q = congFunct collapse (J.push true q) (sym (J.push false q))
      ∙ sym (rUnit (S.merid q))
    collapse-sigma : (x : S.Susp Q) → collapse (sigma x) ≡ x
    collapse-sigma S.north = refl
    collapse-sigma S.south = refl
    collapse-sigma (S.merid q i) j = compPath→Square
      (sym (rUnit (cong collapse (arc q))) ∙ edge q ∙ lUnit (S.merid q)) i j
    coordinate = Coordinate.Coordinate.equivalence Q
    inverse : (x : S.Susp Q) → sigma x ≡ invEq coordinate x
    inverse x = isoFunInjective (equivToIso coordinate) _ _
      (collapse-sigma x ∙ sym (secEq coordinate x))
    sigma-equivalence : S.Susp Q ≃ Carrier
    sigma-equivalence = sigma , subst isEquiv (sym (funExt inverse)) (invEquiv coordinate .snd)

  Observation : (Y : Type ℓY) → Type (ℓ-max ℓQ ℓY)
  Observation Y = Σ Y (λ n → Σ Y (λ s → Q → n ≡ s))
  observe : {Y : Type ℓY} → (Carrier → Y) → Observation Y
  observe f = f (J.inl true) , f (J.inl false) , λ q → cong f (arc q)

  observation-equivalence : {Y : Type ℓY} → (Carrier → Y) ≃ Observation Y
  observation-equivalence = compEquiv (preCompEquiv sigma-equivalence)
    (isoToEquiv (invIso S.funSpaceSuspIso))

  Charts : {Y : Type ℓY} → Observation Y → Type (ℓ-max ℓQ ℓY)
  Charts z = fiber observe z
  chart-contractible : {Y : Type ℓY} (z : Observation Y) → isContr (Charts z)
  chart-contractible z = observation-equivalence .snd .equiv-proof z
  unique : {Y : Type ℓY} {z : Observation Y} (a b : Charts z) → a ≡ b
  unique {z = z} = isContr→isProp (chart-contractible z)

  fixed : {Y : Type ℓY} (f : Carrier → Y)
    (curve : Q → f (J.inl true) ≡ f (J.inl false))
    (marks : (q : Q) → cong f (arc q) ≡ curve q)
    → Charts (f (J.inl true) , f (J.inl false) , curve)
  fixed f curve marks = f , λ i → f (J.inl true) , f (J.inl false) , λ q → marks q i

  post : {Y : Type ℓY} {Z : Type ℓZ} → (Y → Z) → Observation Y → Observation Z
  post g z = g (z .fst) , g (z .snd .fst) , λ q → cong g (z .snd .snd q)
  post-chart : {Y : Type ℓY} {Z : Type ℓZ} (g : Y → Z) {z : Observation Y}
    → Charts z → Charts (post g z)
  post-chart g (f , p) = (g ∘ f) , cong (post g) p

  module Reading (q₀ q₁ q₂ q₃ : Q) where
    Shape : {Y : Type ℓY} → Observation Y → Type ℓY
    Shape z = R.Oriented (z .snd .snd q₀) (z .snd .snd q₁)
      (z .snd .snd q₂) (z .snd .snd q₃)
    Native = R.Oriented (arc q₀) (arc q₁) (arc q₂) (arc q₃)

    action : {Y : Type ℓY} {z : Observation Y} → Charts z → Native → Shape z
    action (f , p) d = subst Shape p (R.map-square f d)

    literal : {Y : Type ℓY} (f : Carrier → Y)
      (curve : Q → f (J.inl true) ≡ f (J.inl false))
      (marks : (q : Q) → cong f (arc q) ≡ curve q) (d : Native)
      → action (fixed f curve marks) d
        ≡ Edges.mapped f (marks q₀) (marks q₁) (marks q₂) (marks q₃) d
    literal f curve marks d = refl

    same : {Y : Type ℓY} {z : Observation Y} (a b : Charts z) (d : Native)
      → action a d ≡ action b d
    same a b d = cong (λ c → action c d) (unique a b)

    post-action : {Y : Type ℓY} {Z : Type ℓZ} (g : Y → Z) {z : Observation Y}
      (a : Charts z) (d : Native)
      → R.map-square g (action a d) ≡ action (post-chart g a) d
    post-action g (f , p) d = sym (substCommSlice Shape
      (λ z → Shape (post g z)) (λ _ → R.map-square g) p (R.map-square f d))
