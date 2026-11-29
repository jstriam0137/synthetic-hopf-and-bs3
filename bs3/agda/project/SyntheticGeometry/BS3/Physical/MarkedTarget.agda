{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.MarkedTarget where

-- Postcompose a marked map and then append specified target paths.
-- The full operation commutes with marked source reindexing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.MarkedMaps as M

private
  variable ℓI ℓW ℓX ℓY ℓZ : Level

change : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  {src : I → X} {dst : I → Y} {target : I → Z}
  (post : Y → Z) (tail : (v : I) → post (dst v) ≡ target v)
  → M.Maps src dst → M.Maps src target
change post tail (f , mark) = post ∘ f , λ v → cong post (mark v) ∙ tail v

compare : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  {src : I → X} {dst : I → Y} {target : I → Z}
  (post : Y → Z) (tail : (v : I) → post (dst v) ≡ target v)
  {f g : M.Maps src dst} → M.Compare f g → M.Compare (change post tail f) (change post tail g)
compare post tail h = M.from-path (cong (change post tail) (M.to-path h))

pre-natural : {I : Type ℓI} {W : Type ℓW} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  {start : I → W} {src : I → X} {dst : I → Y} {target : I → Z}
  (e : W → X) (beta : (v : I) → e (start v) ≡ src v)
  (post : Y → Z) (tail : (v : I) → post (dst v) ≡ target v) (f : M.Maps src dst)
  → change post tail (M.pre e beta f) ≡ M.pre e beta (change post tail f)
pre-natural e beta post tail f = ΣPathP (refl , funExt λ v →
  cong (_∙ tail v) (cong-∙ post (cong (f .fst) (beta v)) (f .snd v))
  ∙ sym (assoc (cong (post ∘ f .fst) (beta v)) (cong post (f .snd v)) (tail v)))
