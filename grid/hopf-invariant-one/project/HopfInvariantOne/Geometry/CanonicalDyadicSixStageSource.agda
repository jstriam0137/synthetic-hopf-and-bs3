{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-trans; <-+ˡ; <-irrefl)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.StableSphereFirstPrimitivePage as Page
import HopfInvariantOne.Geometry.CanonicalDyadicMilnorSource as Line
import HopfInvariantOne.Geometry.CanonicalSphereFirstDualPage as Cycles
import HopfInvariantOne.Geometry.RelativeOperationDual as Rel
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.CubicFrobenius as Power
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Pos
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as BG
import HopfInvariantOne.Algebra.MilnorFirstLineUnique as Unique

module Window (b w : ℕ) (room : w ≤ suc b) where
  private
    room′ : w ≤ 4 + b
    room′ = ≤-trans room (3 , refl)
    module T = Stages.Window (suc b) w room using (Layer; Tower)
    module U = Stages.Window (4 + b) w room′ using (Layer)
    module S = Sphere.Window.At (suc b) w room 5 using (first; continuation; module I)
    module I = S.I using (module S; observations)
    module Copy {k l : ℕ} {X : Pointed₀} (a : T.Layer k X) (p : k + suc b ≡ l + (4 + b)) where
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
  Continuation = T.Tower 5 I.S.next
  presentation : PT.∥ Continuation ∥₁
  presentation = S.continuation
  module In (j : ℕ) (ok : Power.twoPower j ≤ w) where
    q = Power.twoPower j
    m = b + q
    private
      module D = Rel.At I.observations (5 + m) using (coordinates; π)
      off : 8 + b ≡ (8 + b) + q → Empty.⊥
      off eq = <-irrefl (subst ((8 + b) <_) (sym eq) (subst (_< (8 + b) + q) (+-zero (8 + b)) (<-+ˡ {k = 8 + b} (Pos.twoPower-positive j))))
      incoming-prop : isProp (D.π .fst)
      incoming-prop a c = sym (retEq (D.coordinates .fst) a) ∙ cong (invEq (D.coordinates .fst))
        (funExt λ j → funExt λ p → Empty.rec (off p)) ∙ retEq (D.coordinates .fst) c
    module Actual (tail : Continuation) where
      private
        shorter : Line.Window.Continuation (3 + b) w room′
        shorter = Copy.layer {k = 4} {l = 1} (tail .fst) refl , Copy.layer {k = 3} {l = 0} (tail .snd .fst) refl , tt
        module L = Line.Window.In.Actual (3 + b) w room′ j ok shorter using (equivalence; geometric-generator; generator)
        module A = Page.Window.In.Actual (3 + b) w room′ q (Pos.twoPower-positive j) ok shorter using (classes)
        module V = Six.Window.Selected (suc b) w room (S.first , tail) using (actual)
        module W = Real.SixLayerRealization V.actual using (earlyTower)
      module Q = Shift.Window W.earlyTower (2 + m) using (source; geometric-d₂)
      E₂ = H.Construction.Homology Q.source
      private
        module C = Cycles.NoBoundaries Q.source incoming-prop using (classes)
        to-layer = compGroupEquiv (invGroupEquiv C.classes) A.classes
      equivalence : AbGroupEquiv E₂ (BG.H.Homology j)
      equivalence = compGroupEquiv to-layer L.equivalence
      generator : E₂ .fst
      generator = invEq (to-layer .fst) L.geometric-generator
      reads : equivalence .fst .fst generator ≡ BG.class j
      reads = cong (L.equivalence .fst .fst) (secEq (to-layer .fst) L.geometric-generator) ∙ L.generator
      recognize : (x : E₂ .fst) → (x ≡ AbGroupStr.0g (E₂ .snd) → Empty.⊥) → x ≡ generator
      recognize x nz = sym (retEq (equivalence .fst) x) ∙ cong (invEq (equivalence .fst)) (unit ∙ sym reads) ∙ retEq (equivalence .fst) generator
        where
        unit : equivalence .fst .fst x ≡ BG.class j
        unit = Unique.nonzero-is-h j (equivalence .fst .fst x) (λ eq → nz (sym (retEq (equivalence .fst) x)
          ∙ cong (invEq (equivalence .fst)) (eq ∙ sym (IsGroupHom.pres1 (equivalence .snd))) ∙ retEq (equivalence .fst) _))
