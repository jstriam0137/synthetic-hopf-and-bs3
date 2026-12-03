{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.PairGridSwapPackages9 where

-- The actual block swap, including its non-judgmental rank equality,
-- induces an equivalence of complete cochains.  Its coefficient law is
-- retained, so universality of an identity section transfers to the other
-- unit axis without changing ambient support.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Nat.Properties using (+-comm)
import Cubical.Data.Nat.Order as O
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells using (rank)
open import Hopf.Geometry.GridUnitPrincipalCarriers using (left; right)
open import Hopf.Foundations.OpaquePathComposition using (mapThen)
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Geometry.GridUnitPrincipalCarriers as Axes
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.CochainCoordinateChange as Coordinate
import Hopf.Cochains.CochainShapeChange9 as Shapes

module Construction (a : AlgebraCase) where
  module D = Data.Construction a
    using (AmbientInput; AmbientFace; AmbientProper; ambient-rank;
      ambient-weaken; ambient-face-prop; ambient-proper-prop)
  module A = Axes.Construction a using (AxisBoundary)
  module C = Core.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank using (Cochain9; const9; res9)
  module P = Post.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank using (post9)
  module S = Shapes.Construction D.AmbientInput
    using (Shape; proper; inclusive; weaken; rank; shapePath; Change9; change; module Between)

  swap : D.AmbientInput → D.AmbientInput
  swap p = snd p , fst p

  swapIso : Iso D.AmbientInput D.AmbientInput
  Iso.fun swapIso = swap
  Iso.inv swapIso = swap
  Iso.sec swapIso p = refl
  Iso.ret swapIso p = refl

  swapRank : (p : D.AmbientInput) → D.ambient-rank (swap p) ≡ D.ambient-rank p
  swapRank p = +-comm (rank (snd p)) (rank (fst p))

  swapFace : {p q : D.AmbientInput} → D.AmbientFace p q → D.AmbientFace (swap p) (swap q)
  swapFace h = snd h , fst h

  swapProper : {p q : D.AmbientInput} → D.AmbientProper p q →
    D.AmbientProper (swap p) (swap q)
  swapProper {p} {q} h = swapFace (fst h) ,
    subst2 O._<_ (sym (swapRank p)) (sym (swapRank q)) (snd h)

  actual pulled : S.Shape
  S.proper actual p q = D.AmbientProper p q , D.ambient-proper-prop p q
  S.inclusive actual p q = D.AmbientFace p q , D.ambient-face-prop p q
  S.weaken actual p q h = D.ambient-weaken h
  S.rank actual = D.ambient-rank
  S.proper pulled p q = D.AmbientProper (swap p) (swap q) , D.ambient-proper-prop (swap p) (swap q)
  S.inclusive pulled p q = D.AmbientFace (swap p) (swap q) , D.ambient-face-prop (swap p) (swap q)
  S.weaken pulled p q h = D.ambient-weaken h
  S.rank pulled p = D.ambient-rank (swap p)

  abstract
    properPath : S.proper pulled ≡ S.proper actual
    properPath = funExt λ p → funExt λ q → Σ≡Prop (λ _ → isPropIsProp)
      (hPropExt (D.ambient-proper-prop (swap p) (swap q)) (D.ambient-proper-prop p q)
        (swapProper {p = swap p} {q = swap q}) (swapProper {p = p} {q = q}))

    facePath : S.inclusive pulled ≡ S.inclusive actual
    facePath = funExt λ p → funExt λ q → Σ≡Prop (λ _ → isPropIsProp)
      (hPropExt (D.ambient-face-prop (swap p) (swap q)) (D.ambient-face-prop p q)
        (swapFace {p = swap p} {q = swap q}) (swapFace {p = p} {q = q}))

    shapePath : pulled ≡ actual
    shapePath = S.shapePath pulled actual properPath facePath (funExt swapRank)

  module Coordinates = Coordinate.Construction D.AmbientInput D.AmbientProper
    D.AmbientFace D.ambient-weaken D.ambient-rank using (change9; module Pulled)
  module Pull = Coordinates.Pulled D.AmbientInput (isoToEquiv swapIso)
    using (Change9; coordinateEquiv; constant; postcomposition; module Source; module SourcePost)
  module Shape = S.Between pulled actual using (cochainEquiv; constant; postcomposition)

  abstract
    coordinates : Pull.Change9
    coordinates = Coordinates.change9 {A = D.AmbientInput} (isoToEquiv swapIso)

    shape : S.Change9 pulled actual
    shape = S.change {before = pulled} {after = actual} shapePath

    coordinatesIsChange : coordinates ≡
      Coordinates.change9 {A = D.AmbientInput} (isoToEquiv swapIso)
    coordinatesIsChange = refl

    shapeIsChange : shape ≡ S.change {before = pulled} {after = actual} shapePath
    shapeIsChange = refl

  swapEquiv : (U : D.AmbientInput → Type₀) (X : Type₀) →
    C.Cochain9 U X ≃ C.Cochain9 (U ∘ swap) X
  swapEquiv U X = compEquiv (Pull.coordinateEquiv coordinates U X)
    (Shape.cochainEquiv shape (U ∘ swap) X)

  swapConstant : (U : D.AmbientInput → Type₀) (X : Type₀) (x : X) →
    equivFun (swapEquiv U X) (C.const9 U x) ≡ C.const9 (U ∘ swap) x
  swapConstant U X x = mapThen
    (Pull.Source.Cochain9 (U ∘ swap) X) (C.Cochain9 (U ∘ swap) X)
    (equivFun (Shape.cochainEquiv shape (U ∘ swap) X))
    (equivFun (Pull.coordinateEquiv coordinates U X) (C.const9 U x))
    (Pull.Source.const9 (U ∘ swap) x) (C.const9 (U ∘ swap) x)
    (Pull.constant coordinates U X x) (Shape.constant shape (U ∘ swap) X x)

