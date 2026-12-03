{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; _and_; _⊕_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients using (equal; partition)
import HopfInvariantOne.Algebra.SquarefreePartitionExpansion as Part
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C
import HopfInvariantOne.Geometry.EMSquarefreeExternalTerms as E

module PartSum = Part.Construction BoolCR using (partitionSum)
fold : (l : ℕ) (m : Mask l) (f : Mask l → Mask l → Bool) →
  C.sum m Scalars (λ t → f (E.masks m t .fst) (E.masks m t .snd)) ≡ PartSum.partitionSum l m f
fold zero tt f = refl
fold (suc l) (false , m) f = fold l m (λ a b → f (false , a) (false , b))
fold (suc l) (true , m) f = cong₂ _⊕_ (fold l m (λ a b → f (true , a) (false , b))) (fold l m (λ a b → f (false , a) (true , b)))

module At (n : ℕ) where
  module Eᵢ = E.At n
  module M = Eᵢ.M
  open M using (module G; module S; module T)
  matrix : {l : ℕ} (ks : V.Vec ℕ l) (v : S.family ks) (law : M.primitive-family ks v) (a b : Mask l)
    (ρ : (d : ℕ) → AbGroupHom (T.Gr d) Scalars)
    (reads : (x y : Mask l) → let z = Eᵢ.tensor ks v x y in ρ (z .fst) .fst (z .snd) ≡ equal l a x and equal l b y)
    (m : Mask l) → ρ (weight ks m) .fst (coHomFun (weight ks m) G.add (S.product ks v m)) ≡ partition l a b m
  matrix {l} ks v law a b ρ reads m = Eᵢ.coefficient Scalars ρ ks v law m
    ∙ cong (C.sum m Scalars) (funExt λ t → reads (E.masks m t .fst) (E.masks m t .snd))
    ∙ fold l m (λ x y → equal l a x and equal l b y) ∙ Part.Kronecker.coefficient l a b m
