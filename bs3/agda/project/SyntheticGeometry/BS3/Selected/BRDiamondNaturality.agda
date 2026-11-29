{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.BRDiamondNaturality where

-- Naturality of the retained Buchholtz--Rijke square, including its two
-- chosen end caps.  All paths and path families are ordinary fibrant data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.JoinDiamond as BR
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

private variable ℓ ℓ′ : Level

SquareAt : (A : Type ℓ) → A → A → A → A → Type ℓ
SquareAt A a a′ b b′ =
  R.Oriented (Jn.push a b) (Jn.push a′ b′) (Jn.push a b′) (Jn.push a′ b)

square-twist : (A : Type ℓ) {a a′ : A} (p : a ≡ a′)
  → PathP (λ i → SquareAt A a′ (p i) a (p i))
    (R.vertical (Jn.push a′ a) (Jn.push a a))
    (R.horizontal (Jn.push a′ a) (Jn.push a′ a′))
square-twist A {a} {a′} p i =
  BR.Shape.square A A a′ (p i) a (p i) (BR.Diagonal.twist A p i)

square-twist-refl : (A : Type ℓ) (a : A)
  → square-twist A (refl {x = a}) ≡ R.switch (Jn.push a a)
square-twist-refl A a h i = compPath→Square
  (JRefl (λ a′ p → PathP (λ i → BR.Shape.Diamond A A a′ (p i) a (p i))
    (BR.Shape.vertical A A a′ a a) (BR.Shape.horizontal A A a′ a a′))
    (sym (rCancel (rCancel (Jn.push a a)))) h i)

module Map {A : Type ℓ} {B : Type ℓ′} (f : A → B) where
  join-map = Jn.join→ f f
  map-square : {a a′ b b′ : A} → SquareAt A a a′ b b′
    → SquareAt B (f a) (f a′) (f b) (f b′)
  map-square = R.map-square join-map

  vertical : (a a′ b : A)
    → map-square (R.vertical (Jn.push a b) (Jn.push a′ b))
      ≡ R.vertical (Jn.push (f a) (f b)) (Jn.push (f a′) (f b))
  vertical a a′ b = R.Mapping.vertical-cap join-map (Jn.push a b) (Jn.push a′ b)

  horizontal : (a b b′ : A)
    → map-square (R.horizontal (Jn.push a b) (Jn.push a b′))
      ≡ R.horizontal (Jn.push (f a) (f b)) (Jn.push (f a) (f b′))
  horizontal a b b′ = R.Mapping.horizontal-cap join-map (Jn.push a b) (Jn.push a b′)

  TwistNatural : {a a′ : A} → a ≡ a′ → Type ℓ′
  TwistNatural {a} {a′} p =
    PathP (λ h → PathP (λ i → SquareAt B (f a′) (f (p i)) (f a) (f (p i)))
      (vertical a′ a a h) (horizontal a′ a a′ h))
      (λ i → map-square (square-twist A p i))
      (square-twist B (cong f p))

  twist : {a a′ : A} (p : a ≡ a′) → TwistNatural p
  twist {a} = J (λ a′ p → TwistNatural p) base
    where
    source-beta : (λ i → map-square (square-twist A (refl {x = a}) i))
      ≡ (λ i → map-square (R.switch (Jn.push a a) i))
    source-beta h i j k = join-map (square-twist-refl A a h i j k)
    base : TwistNatural (refl {x = a})
    base = subst2
      (λ d e → Square d e (vertical a a a) (horizontal a a a))
      (sym source-beta)
      (sym (square-twist-refl B (f a)))
      (compPath→Square (R.Mapping.cap-switch join-map (Jn.push a a)))

module Suspension {A : Type ℓ} {B : Type ℓ′} (f : A → B) where
  sf = S.suspFun f
  module M = Map sf
  square : (s : S.Susp A) → SquareAt (S.Susp A) S.south s S.north s
  square s = BR.Shape.square (S.Susp A) (S.Susp A) S.south s S.north s
    (BR.Suspension.diamond A s)
  target : (s : S.Susp B) → SquareAt (S.Susp B) S.south s S.north s
  target s = BR.Shape.square (S.Susp B) (S.Susp B) S.south s S.north s
    (BR.Suspension.diamond B s)

  natural : (s : S.Susp A) → M.map-square (square s) ≡ target (sf s)
  natural S.north = M.vertical S.south S.north S.north
  natural S.south = M.horizontal S.south S.north S.south
  natural (S.merid a i) h = M.twist (S.merid a) h i
