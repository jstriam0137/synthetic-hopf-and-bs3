{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalSixStageMilnorSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; znots)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereFirstDualPage as Cycle
import HopfInvariantOne.Geometry.DegreeSixteenCanonicalMilnorLine as Line
import HopfInvariantOne.Geometry.RelativeOperationDual as Rel
import HopfInvariantOne.Geometry.RelativeFirstDifferentialKernels as Kernels
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as BG
import HopfInvariantOne.Algebra.WangBigradedOperations as O

private
  module T = Stages.Window 53 17 (36 , refl) using (Layer; Tower)
  module U = Stages.Window 56 17 (39 , refl) using (Layer)
  module S = Sphere.Window.At 53 17 (36 , refl) 5 using (first; continuation; module I)
  module I = S.I using (module S; observations)
  module Copy {k l : ℕ} {X : Pointed₀} (a : T.Layer k X) (p : k + 53 ≡ l + 56) where
    module F = T.Layer a using (L; obs; offset; within; degree; connected; Killed; kills; kills-preceding)
    layer : U.Layer l X
    U.Layer.L layer = F.L
    U.Layer.obs layer = F.obs
    U.Layer.offset layer = F.offset
    U.Layer.within layer = F.within
    U.Layer.degree layer j = cong (λ k → (2 + k) + F.offset j) (sym p) ∙ F.degree j
    U.Layer.connected layer = subst (λ k → isConnected (3 + k) (typ X)) p F.connected
    U.Layer.kills layer r ok = subst F.Killed (cong (λ k → (2 + k) + r) p) (F.kills r ok)
    U.Layer.kills-preceding layer r ok = subst F.Killed (cong (λ k → suc k + r) p) (F.kills-preceding r ok)
  module D = Rel.At I.observations 73 using (coordinates; π)
  incoming-prop : isProp (D.π .fst)
  incoming-prop a b = sym (retEq (D.coordinates .fst) a) ∙ cong (invEq (D.coordinates .fst))
    (funExt λ j → funExt λ p → Empty.rec (znots (cong (_∸ 60) p))) ∙ retEq (D.coordinates .fst) b

Continuation = T.Tower 5 I.S.next
presentation : PT.∥ Continuation ∥₁
presentation = S.continuation
module Actual (tail : Continuation) where
  private
    module F = T.Layer (tail .fst) using (module S)
    module G = T.Layer (tail .snd .fst) using (module S)
    shorter : Line.Continuation
    shorter = Copy.layer {k = 4} {l = 1} (tail .fst) refl , Copy.layer {k = 3} {l = 0} (tail .snd .fst) refl , tt
    module L = Line.Actual shorter using (E₂; equivalence; h₄; generator)
    module R = Six.Window.Selected 53 17 (36 , refl) (S.first , tail) using (actual)
  module SixLayers = Real.SixLayerRealization R.actual using (earlyTower; module EarlyWindow)
  module P = SixLayers.EarlyWindow 70 using (source; geometric-d₂; module Differential)
  module Q = Shift.Window SixLayers.earlyTower 70 using (source; geometric-d₂; module Differential)
  private
    module A = Cycle.Actual shorter using (geometric-cycles; classes)
    module B = H.Construction P.source using (Cycles; cycle≡)
    module C = H.Construction Q.source using (Cycles; cycle≡)
    module K = Kernels.At G.S.projection F.S.projection 71 using (module On)
    pin : AbGroupEquiv A.geometric-cycles B.Cycles
    pin .fst = isoToEquiv (iso (λ z → z .fst , K.On.to-pinned (z .fst) (z .snd)) (λ z → z .fst , K.On.to-shifted (z .fst) (z .snd))
      (λ z → B.cycle≡ refl) (λ z → C.cycle≡ refl))
    pin .snd = makeIsGroupHom λ _ _ → B.cycle≡ refl
    module B₀ = Cycle.NoBoundaries P.source incoming-prop using (classes)
    module C₀ = Cycle.NoBoundaries Q.source incoming-prop using (classes)
    pinned-to-layer = compGroupEquiv (invGroupEquiv B₀.classes) (compGroupEquiv (invGroupEquiv pin) A.classes)
    shifted-to-layer = compGroupEquiv (invGroupEquiv C₀.classes) A.classes
  pinned : AbGroupEquiv P.Differential.SH.Homology (O.At.Source 0)
  pinned = compGroupEquiv pinned-to-layer L.equivalence
  shifted : AbGroupEquiv Q.Differential.SH.Homology (O.At.Source 0)
  shifted = compGroupEquiv shifted-to-layer L.equivalence
  h₄ : P.Differential.SH.Homology .fst
  h₄ = invEq (pinned-to-layer .fst) L.h₄
  generator : pinned .fst .fst h₄ ≡ BG.class 4
  generator = cong (L.equivalence .fst .fst) (secEq (pinned-to-layer .fst) L.h₄) ∙ L.generator
