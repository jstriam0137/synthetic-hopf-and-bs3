{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalTowerWindow where

-- A coherent geometric d₂ window using the actual canonical loop-to-fiber
-- boundary.  All groups are π_(n+2) of the explicitly looped spaces; no
-- comparison to a differently normalized LES convention is implicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.ExactCouple.FiniteWindow as W

private
  variable
    ℓ : Level

module Window (tower : TowerSix ℓ) (n r : ℕ) where
  open TowerSix tower

  -- The smallest displayed loop number is 1+r.  This ensures that the
  -- fiber targets used in pointed boundary naturality are homogeneous.
  f₀ = Ω^→ (4 + r) i₀
  f₁ = Ω^→ (3 + r) i₁
  f₂ = Ω^→ (2 + r) i₂
  f₂↑ = Ω^→ (3 + r) i₂
  f₃ = Ω^→ (2 + r) i₃
  f₄ = Ω^→ (1 + r) i₄

  module L₀ = Sequence f₀ n
  module L₁ = Sequence f₁ n
  module L₂ = Sequence f₂ n
  module L₂↑ = Sequence f₂↑ n
  module L₃ = Sequence f₃ n
  module L₄ = Sequence f₄ n

  source : H.ShortComplex ℓ
  H.ShortComplex.Incoming source = πAb n (fiber∙ f₀)
  H.ShortComplex.Middle source = πAb n (fiber∙ f₁)
  H.ShortComplex.Outgoing source = πAb n (fiber∙ f₂)
  H.ShortComplex.incoming source = compGroupHom L₀.projection L₁.boundary
  H.ShortComplex.outgoing source = compGroupHom L₁.projection L₂.boundary
  H.ShortComplex.square-zero source x =
    cong (L₂.boundary .fst) (L₁.projection-boundary-zero (L₀.projection .fst x))
    ∙ IsGroupHom.pres1 (L₂.boundary .snd)

  target : H.ShortComplex ℓ
  H.ShortComplex.Incoming target = πAb n (fiber∙ f₂↑)
  H.ShortComplex.Middle target = πAb n (fiber∙ f₃)
  H.ShortComplex.Outgoing target = πAb n (fiber∙ f₄)
  H.ShortComplex.incoming target = compGroupHom L₂↑.projection L₃.boundary
  H.ShortComplex.outgoing target = compGroupHom L₃.projection L₄.boundary
  H.ShortComplex.square-zero target x =
    cong (L₄.boundary .fst) (L₃.projection-boundary-zero (L₂↑.projection .fst x))
    ∙ IsGroupHom.pres1 (L₄.boundary .snd)

  window : W.SecondaryWindow ℓ
  W.SecondaryWindow.source window = source
  W.SecondaryWindow.target window = target
  W.SecondaryWindow.B window = πAb n ((Ω^ (3 + r)) X₂)
  W.SecondaryWindow.C window = πAb n ((Ω^ (3 + r)) X₃)
  W.SecondaryWindow.boundary window = L₁.projection
  W.SecondaryWindow.step window = L₂↑.forward
  W.SecondaryWindow.layer window = L₃.boundary
  W.SecondaryWindow.priorBoundary window = L₂↑.projection
  W.SecondaryWindow.nextLayer window = L₂.boundary
  W.SecondaryWindow.source-outgoing window e = refl
  W.SecondaryWindow.target-incoming window e = refl
  W.SecondaryWindow.boundary-source-incoming window e =
    L₁.projection-boundary-zero (L₀.projection .fst e)
  W.SecondaryWindow.target-outgoing-layer window c =
    cong (L₄.boundary .fst) (L₃.projection-boundary-zero c)
    ∙ IsGroupHom.pres1 (L₄.boundary .snd)
  W.SecondaryWindow.nextLayer-after-step window = L₂.boundary-loop-forward-zero
  W.SecondaryWindow.exact-next-layer window = L₂.kernel-boundary
  W.SecondaryWindow.exact-step window = L₂↑.kernel-forward

  module Differential = W.Construction window

  geometric-d₂ : AbGroupHom Differential.SH.Homology Differential.TH.Homology
  geometric-d₂ = Differential.d2Hom
