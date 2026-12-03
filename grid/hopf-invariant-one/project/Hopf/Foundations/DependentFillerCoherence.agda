{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.DependentFillerCoherence where

-- A complete filler over a fibrant family includes its free final face.
-- This is a dependent singleton. Fixing the final face as well would
-- change the type; no contractibility of that type is claimed. Primitive
-- Sub types cannot be substituted for A: they are not fibrant Type data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

private
  variable ℓA ℓB ℓC : Level

module Complete (A : I → Type ℓA) (bottom : A i0) where
  Filler : Type ℓA
  Filler = singlP A bottom

  contractible : isContr Filler
  contractible = isContrSinglP A bottom

  compare : (u v : Filler) → u ≡ v
  compare = isContr→isProp contractible

  comparePaths : (u v : Filler) → isProp (u ≡ v)
  comparePaths = isProp→isSet compare

  composition : (u v w : Filler) →
    compare u v ∙ compare v w ≡ compare u w
  composition u v w = comparePaths u w _ _

  top : Filler → A i1
  top = fst

  topComparison : (u v : Filler) → top u ≡ top v
  topComparison u v = cong top (compare u v)

module Map (A : I → Type ℓA) (B : I → Type ℓB)
  (bottom : A i0) (f : (i : I) → A i → B i) where
  module Source = Complete A bottom
  module Target = Complete B (f i0 bottom)

  map : Source.Filler → Target.Filler
  map (a , p) = f i1 a , (λ i → f i (p i))

  naturality : (u v : Source.Filler) →
    cong map (Source.compare u v) ≡ Target.compare (map u) (map v)
  naturality u v = Target.comparePaths (map u) (map v) _ _

  followedBy : (u v : Source.Filler) (w : Target.Filler) →
    cong map (Source.compare u v) ∙ Target.compare (map v) w
    ≡ Target.compare (map u) w
  followedBy u v w = Target.comparePaths (map u) w _ _

module Composition (A : I → Type ℓA) (B : I → Type ℓB)
  (C : I → Type ℓC) (bottom : A i0)
  (g : (i : I) → A i → B i) (f : (i : I) → B i → C i) where
  module G = Map A B bottom g
  module F = Map B C (g i0 bottom) f
  module FG = Map A C bottom (λ i a → f i (g i a))

  mapsCompose : (u : G.Source.Filler) → F.map (G.map u) ≡ FG.map u
  mapsCompose u = refl

  comparisonsCompose : (u v : G.Source.Filler) →
    cong F.map (cong G.map (G.Source.compare u v))
    ≡ FG.Target.compare (FG.map u) (FG.map v)
  comparisonsCompose u v = FG.Target.comparePaths (FG.map u) (FG.map v) _ _

module Square {A : Type ℓA} (left right : I → A)
  (bottom : left i0 ≡ right i0) where
  -- The two side edges are encoded by an ordinary fibrant path family.
  -- The top edge and the square are both part of the complete package.
  module Fillers = Complete (λ i → left i ≡ right i) bottom
  open Fillers public
