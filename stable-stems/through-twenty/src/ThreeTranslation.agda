{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThreeTranslation where

-- The period of π₃(Map₍*₎(S³, Ω²S⁵)) controls the recentered
-- family of fibres over the bottom 3-sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; IsoΩSphereMap)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; GroupIso→GroupEquiv)
open import LoopDetection using (Killed)
open import PeriodCharts using (along)
import SyntheticGeometry.BS3.Selected.HopfStage as CD
import SyntheticGeometry.BS3.HopfJoin as Hopf
import AdditiveAdjunction as D

X = S₊∙ 3
Y = S₊∙ 5
B = Ω (Ω Y)
M = (X →∙ B ∙)
W = Ω (Ω (Ω B))

private
  module Clutch = Hopf.Construction X CD.sphere3-multiply CD.sphere3-unit-left
    CD.sphere3-unit-right (isConnectedSubtr 2 2 (sphereConnected 3))
  e = isoToEquiv (IsoΩSphereMap {A = B} 3)
  identify : W ≡ M
  identify = ua∙ {A = W} {B = (typ M , fst e refl)} e refl
    ∙ sym (isHomogeneous→∙ {A∙ = X} {B∙ = B} (isHomogeneousPath _ _) (fst e refl))

abstract
  homogeneous : isHomogeneous X
  homogeneous x = ua∙ (Clutch.left x) (CD.sphere3-unit-right x)

  period : Killed 24 (π'Gr 7 Y) → Killed 24 (π'Gr 2 M)
  period h = subst (λ Z → Killed 24 (π'Gr 2 Z)) identify
    (along 24 (GroupIso→GroupEquiv (compGroupIso (D.On.At.adj Y 6)
      (compGroupIso (D.On.At.adj (Ω Y) 5) (compGroupIso (D.On.At.adj B 4)
        (compGroupIso (D.On.At.adj (Ω B) 3) (D.On.At.adj (Ω (Ω B)) 2)))))) h)
