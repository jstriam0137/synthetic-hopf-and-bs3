{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteCanonicalHopfSurvivor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; coHomFun∙; coHomRed; coHom≅coHomRed; 0ₕ; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.HSpaceFirstLineWitness as Hopf
import HopfInvariantOne.Geometry.FirstLineWitnessDegrees as Degrees
import HopfInvariantOne.Geometry.FirstLineWitnessPage as Page
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real

private
  ordinary : {X Y : Pointed₀} (f : X →∙ Y) (s : ℕ)
    → ((x : coHomRed (suc s) ℤ/2 Y) → coHomFun∙ (suc s) f x ≡ 0ₕ∙ (suc s))
    → (x : coHom (suc s) ℤ/2 (typ Y)) → coHomFun (suc s) (f .fst) x ≡ 0ₕ (suc s)
  ordinary {X} {Y} f s kills x = cong (coHomFun (suc s) (f .fst)) (sym (retEq e x))
    ∙ natural (e .fst x) ∙ cong forget (kills (e .fst x))
    where
    e = coHom≅coHomRed s ℤ/2 Y .fst
    forget : coHomRed (suc s) ℤ/2 X → coHom (suc s) ℤ/2 (typ X)
    forget = ST.map fst
    natural : (z : coHomRed (suc s) ℤ/2 Y) → coHomFun (suc s) (f .fst) (ST.map fst z) ≡ forget (coHomFun∙ (suc s) f z)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

module At (n extra w : ℕ) (hs : HSpace (S₊∙ (suc n)))
  (covers : 2 + n ≤ w) (room : w ≤ (3 + extra) + suc n) where
  base = (3 + extra) + suc n
  private
    r = 5 + extra
    module D = Degrees.Parameters n r using (k; p)
    module S = Sphere.Window base w room using (module T; module At)
    module First = S.At 5 using (module I; first; continuation)
    module H = Hopf.HopfMap n hs r using (chosen)
    module P = Page.Using n r H.chosen using (module P; module InTower)
  Continuation = S.T.Tower 5 First.I.S.next
  presentation : PT.∥ Continuation ∥₁
  presentation = First.continuation
  module Actual (tail : Continuation) where
    private
      module L₁ = S.T.Layer (tail .fst) using (module S; kills; Killed)
      module L₂ = S.T.Layer (tail .snd .fst) using (module S)
      module L₃ = S.T.Layer (tail .snd .snd .fst) using (module S)
      module L₄ = S.T.Layer (tail .snd .snd .snd .fst) using (module S)
      align : (2 + (4 + base)) + (2 + n) ≡ P.P.d
      align = solveℕ!
      kills : L₁.Killed P.P.d
      kills = subst L₁.Killed align (L₁.kills (2 + n) covers)
      module Z = P.InTower L₁.S.projection L₂.S.projection L₃.S.projection L₄.S.projection
        (ordinary L₁.S.projection ((suc n) + suc D.k) kills) using (detected)
      module R = Six.Window.Selected base w room (First.first , tail) using (actual)
    second-kills : (x : coHom P.P.d ℤ/2 (typ P.P.F)) → coHomFun P.P.d (L₁.S.projection .fst) x ≡ 0ₕ P.P.d
    second-kills = ordinary L₁.S.projection ((suc n) + suc D.k) kills
    module Tower = Real.SixLayerRealization R.actual using (earlyTower; module EarlyWindow)
    module W = Tower.EarlyWindow D.p using (module Differential; geometric-d₂)
    module Source = W.Differential.SH using (Homology; module Hg)
    module Target = W.Differential.TH using (Homology; module Hg)
    -- The page here is built from the six finite observation layers.
    survivor : PT.∥ Σ[ x ∈ Source.Homology .fst ] (¬ (x ≡ Source.Hg.0g)) × (W.geometric-d₂ .fst x ≡ Target.Hg.0g) ∥₁
    survivor = Z.detected
