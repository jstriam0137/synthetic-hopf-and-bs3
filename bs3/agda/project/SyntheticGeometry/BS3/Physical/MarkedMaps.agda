{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MarkedMaps where

-- Homotopies preserve the specified mark paths, including their full
-- path-level coherence.  This is ordinary cubical sigma equality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath)
open import Cubical.Data.Sigma

private
  variable ℓI ℓX ℓY ℓZ ℓU : Level

Maps : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} → (I → X) → (I → Y) → Type _
Maps {X = X} {Y = Y} src dst = Σ[ f ∈ (X → Y) ] ((b : _) → f (src b) ≡ dst b)
Compare : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {src : I → X} {dst : I → Y}
  → Maps src dst → Maps src dst → Type _
Compare {X = X} {src = src} f g = Σ[ h ∈ ((x : X) → f .fst x ≡ g .fst x) ]
  ((b : _) → h (src b) ∙ g .snd b ≡ f .snd b)

from-path : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {src : I → X} {dst : I → Y}
  {f g : Maps src dst} → f ≡ g → Compare f g
from-path {src = src} {f = f} p = (λ x i → p i .fst x) , λ b →
  Square→compPath (λ i j → p i .snd b j) ∙ sym (rUnit (f .snd b))

to-path : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {src : I → X} {dst : I → Y}
  {f g : Maps src dst} → Compare f g → f ≡ g
to-path {src = src} {f = f} {g = g} (h , fixed) i =
  (λ x → h x i) , λ b j → compPath→Square (fixed b ∙ rUnit (f .snd b)) i j

post : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  {src : I → X} {dst : I → Y} → (k : Y → Z) → Maps src dst → Maps src (k ∘ dst)
post k (f , mark) = k ∘ f , λ b → cong k (mark b)

postcompose : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ} {U : Type ℓU}
  {src : I → X} {dst : I → Y} (k : Y → Z) (l : Z → U) (m : Maps src dst)
  → post l (post k m) ≡ post (l ∘ k) m
postcompose k l m = refl

identity : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {src : I → X} {dst : I → Y}
  (m : Maps src dst) → post (idfun _) m ≡ m
identity m = refl

pre : {I : Type ℓI} {W : Type ℓZ} {X : Type ℓX} {Y : Type ℓY}
  {src : I → X} {start : I → W} {dst : I → Y}
  (e : W → X) → ((b : I) → e (start b) ≡ src b)
  → Maps src dst → Maps start dst
pre e beta (f , mark) = f ∘ e , λ b → cong f (beta b) ∙ mark b

pre-compare : {I : Type ℓI} {W : Type ℓZ} {X : Type ℓX} {Y : Type ℓY}
  {src : I → X} {start : I → W} {dst : I → Y}
  (e : W → X) (beta : (b : I) → e (start b) ≡ src b)
  {f g : Maps src dst} → Compare f g → Compare (pre e beta f) (pre e beta g)
pre-compare e beta h = from-path (cong (pre e beta) (to-path h))

post-compare : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  {src : I → X} {dst : I → Y} (k : Y → Z)
  {f g : Maps src dst} → Compare f g → Compare (post k f) (post k g)
post-compare k h = from-path (cong (post k) (to-path h))

reverse : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {src : I → X} {dst : I → Y}
  {f g : Maps src dst} → Compare f g → Compare g f
reverse h = from-path (sym (to-path h))

compose : {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {src : I → X} {dst : I → Y}
  {f g h : Maps src dst} → Compare f g → Compare g h → Compare f h
compose h k = from-path (to-path h ∙ to-path k)
