{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedSquareWitnessPage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isContr→isProp)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; <-irrefl)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.EMHomotopySupport as Off
import HopfInvariantOne.Geometry.SquareDetectedPageClass as Page
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.ShiftedAbsoluteFirstClass as Abs
import HopfInvariantOne.Comparison.Homology as H

module At (k p j : ℕ) (above : 2 + k ≤ 5 + p) (bound : suc j ≤ 2 + k)
  (f : S₊∙ (5 + p) →∙ S₊∙ (2 + k)) where
  private module P = Page.At k p j above bound f using (F; d; module O; module P; choose)
  module In {B V W U : Pointed₀} (v : B →∙ P.F) (v₃ : V →∙ B) (v₄ : W →∙ V) (v₅ : U →∙ W)
    (kills : (x : coHom P.d ℤ/2 (typ P.F)) → coHomFun P.d (v .fst) x ≡ 0ₕ P.d) where
    private
      module Real = P.P.Tower v v₃ v₄ v₅ using (tower)
      module L = Abs.At Real.tower p using (module From)
    module Q = Shift.Window Real.tower p using (source; geometric-d₂; module Differential)
    Survivor = Σ[ x ∈ Q.Differential.SH.Homology .fst ] (¬ (x ≡ Q.Differential.SH.Hg.0g)) × (Q.geometric-d₂ .fst x ≡ Q.Differential.TH.Hg.0g)
    private
      iso = compGroupEquiv (P.P.I.S.layer-homotopy-equivalence (3 + p)) (πIso P.P.F.singleton (5 + p))
      small : isProp (H.ShortComplex.Incoming Q.source .fst)
      small = isContr→isProp (isOfHLevelRespectEquiv 0 (invEquiv (iso .fst))
        (Off.Support.off-degree-contractible ℤ/2 (4 + p) (2 + k) (λ e → <-irrefl (subst (_≤ (5 + p)) e above))))
      from : P.O.Result → Survivor
      from data₁ = C.element , C.nonzero small no-factor , C.survives
        where
        w = data₁ .fst
        module C = L.From (P.P.P.cl (w .fst))
        no-factor : ¬ (isInIm (πAbMap (3 + p) v) (P.P.P.cl (w .fst)))
        no-factor im = PT.rec (λ ()) (λ { (a , path) → P.O.no-second-lift v kills PT.∣ data₁ ∣₁
          (a , (cong (P.P.I.S.projection ∘∙_) path ∙ w .snd)) }) (P.P.P.factor v (w .fst) im)
    survivor : Witness (cofib∙ (f .fst)) (2 + k) (suc j) bound → PT.∥ Survivor ∥₁
    survivor witness = PT.map from (P.choose witness)
