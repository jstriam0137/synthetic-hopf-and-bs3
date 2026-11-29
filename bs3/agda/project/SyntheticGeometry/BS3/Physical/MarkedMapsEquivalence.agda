{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.MarkedMapsEquivalence where

-- Marked comparison is reflected along an actual equivalence, including
-- the supplied source-mark paths. No unmarked equality is promoted.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.MarkedMaps as M

private
  variable ℓI ℓW ℓX ℓY : Level

pre-equiv : {I : Type ℓI} {W : Type ℓW} {X : Type ℓX} {Y : Type ℓY}
  {src : I → X} {start : I → W} {dst : I → Y}
  (e : W ≃ X) (beta : (v : I) → e .fst (start v) ≡ src v)
  → M.Maps src dst ≃ M.Maps start dst
pre-equiv e beta = Σ-cong-equiv (preCompEquiv e)
  (λ f → equivΠCod (λ v → compPathlEquiv (cong f (beta v))))

pre-readback : {I : Type ℓI} {W : Type ℓW} {X : Type ℓX} {Y : Type ℓY}
  {src : I → X} {start : I → W} {dst : I → Y}
  (e : W ≃ X) (beta : (v : I) → e .fst (start v) ≡ src v) (f : M.Maps src dst)
  → pre-equiv e beta .fst f ≡ M.pre (e .fst) beta f
pre-readback e beta f = refl

reflect : {I : Type ℓI} {W : Type ℓW} {X : Type ℓX} {Y : Type ℓY}
  {src : I → X} {start : I → W} {dst : I → Y}
  (e : W ≃ X) (beta : (v : I) → e .fst (start v) ≡ src v)
  {f g : M.Maps src dst}
  → M.Compare (M.pre (e .fst) beta f) (M.pre (e .fst) beta g)
  → M.Compare f g
reflect e beta h = M.from-path (invEq (congEquiv (pre-equiv e beta)) (M.to-path h))
