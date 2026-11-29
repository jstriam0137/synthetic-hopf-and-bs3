{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedAmbientTail where

-- Paste an actual ambient square with an actual local tail square.
-- The top edge uses the complete ordinary program composition filler.
-- No path-of-paths is flattened into a chain of groupoid equalities.
open import Cubical.Foundations.Prelude
import Hopf.Foundations.NormalizedKan as Kan

private
  variable ℓX ℓS ℓT ℓA ℓE : Level

module Structure {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X → S) (constant : X → E) where
  module N = Kan.Structure unit constant

  extend : {A : Type ℓA} (interpret : A → N.Map)
    {a b c : A} (prefix : a ≡ b) (tail : b ≡ c)
    {start : N.Map} (near : start ≡ interpret a) (far : start ≡ interpret b)
    (bridge : PathP (λ i → start ≡ interpret (prefix i)) near far)
    (local : start ≡ interpret c)
    (localSquare : PathP (λ i → far i ≡ interpret c) local (cong interpret tail)) →
    PathP (λ i → near i ≡ interpret c) local (cong interpret (prefix ∙ tail))
  extend interpret {c = c} prefix tail near far bridge local localSquare i j =
    outS (N.compose {φ = i ∨ ~ i ∨ j ∨ ~ j}
      (λ k → λ { (i = i0) → local j
                 ; (i = i1) → interpret (compPath-filler' prefix tail k j)
                 ; (j = i0) → bridge (~ k) i
                 ; (j = i1) → interpret c })
      (inS (localSquare i j)))

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {E : Type ℓE}
  (unit : X → S) (pre : S → T) (constant : X → E) where
  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant
  module P = Kan.Precompose unit pre constant

  inputNatural : {A : Type ℓA} (interpret : A → Before.N.Map)
    {a b c : A} (prefix : a ≡ b) (tail : b ≡ c)
    {start : Before.N.Map} (near : start ≡ interpret a) (far : start ≡ interpret b)
    (bridge : PathP (λ i → start ≡ interpret (prefix i)) near far)
    (local : start ≡ interpret c)
    (localSquare : PathP (λ i → far i ≡ interpret c) local (cong interpret tail))
    (i j : I) →
    P.map (Before.extend interpret prefix tail near far bridge local localSquare i j)
    ≡ After.extend (λ a → P.map (interpret a)) prefix tail
        (cong P.map near) (cong P.map far) (λ i j → P.map (bridge i j))
        (cong P.map local) (λ i j → P.map (localSquare i j)) i j
  inputNatural interpret prefix tail near far bridge local localSquare i j = refl
