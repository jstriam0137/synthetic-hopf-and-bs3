{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.PairGridSwapCochains9 where

-- The concrete incidence/coordinate packages have their own checked
-- module boundary; the coefficient naturality retains all cochain layers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridUnitPrincipalCarriers using (left; right)
open import Hopf.Foundations.OpaquePathComposition using (mapThen)
import Hopf.Cochains.PairGridSwapPackages9 as Packages

module Construction (a : AlgebraCase) where
  module B = Packages.Construction a
    using (module D; module A; module C; module P; module Pull; module Shape;
      coordinates; shape; swap; swapEquiv; swapConstant)
  open B public

  swapPost : (U : D.AmbientInput → Type₀) (X Y : Type₀) (h : X → Y)
    (s : C.Cochain9 U X) → equivFun (swapEquiv U Y) (P.post9 U h s)
      ≡ P.post9 (U ∘ swap) h (equivFun (swapEquiv U X) s)
  swapPost U X Y h s = mapThen
    (Pull.Source.Cochain9 (U ∘ swap) Y) (C.Cochain9 (U ∘ swap) Y)
    (equivFun (Shape.cochainEquiv shape (U ∘ swap) Y))
    (equivFun (Pull.coordinateEquiv coordinates U Y) (P.post9 U h s))
    (Pull.SourcePost.post9 (U ∘ swap) h (equivFun (Pull.coordinateEquiv coordinates U X) s))
    (P.post9 (U ∘ swap) h (equivFun (swapEquiv U X) s))
    (Pull.postcomposition coordinates U X Y h s)
    (Shape.postcomposition shape (U ∘ swap) X Y h
      (equivFun (Pull.coordinateEquiv coordinates U X) s))

  axisEquiv : (X : Type₀) → C.Cochain9 (A.AxisBoundary left) X
    ≃ C.Cochain9 (A.AxisBoundary right) X
  axisEquiv X = swapEquiv (A.AxisBoundary left) X

  preservesUniversal : (U : D.AmbientInput → Type₀) (X Y : Type₀)
    (s : C.Cochain9 U X) → isEquiv (λ (h : X → Y) → P.post9 U h s) →
    isEquiv (λ (h : X → Y) → P.post9 (U ∘ swap) h (equivFun (swapEquiv U X) s))
  preservesUniversal U X Y s universal = subst isEquiv
    (funExt (λ h → swapPost U X Y h s))
    (snd (compEquiv ((λ h → P.post9 U h s) , universal) (swapEquiv U Y)))
