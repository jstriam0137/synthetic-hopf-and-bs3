{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbePairedLift where

-- Keep only the low comparison path jointly with the probe. Its
-- rotation and calibration depend on just a single degree-60 row.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import AdamsTerms using (H)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
import ProbeTailRotation

private module ProbeRotationRestriction where
  -- The same middle coordinates compute every class of degree 59
  -- after the adjustment. This is the degree in which homotopies
  -- between representatives of the third row could vary.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Data.Sigma using (_×_; Σ-syntax)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂; rec)
  open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
  open import StableProfiles using (P3)
  open import TwentyRelativeDomain using (K; coordinates)
  open import ProbeRotationColumns using (M)
  open import ProbeHighResidual using (Tail; connected)
  import MarkedLowStage
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  import ProbeRotationColumns
  import ProbeResidualSpace
  import ProbeRotationAction
  open IsGroupHom

  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
  import Cubical.HITs.SetTruncation as ST
  module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
    open MarkedLowStage.Over X o using (low; cut; module C)
    open ProbeTailRotation.Over X o using (b)
    module A = ProbeRotationAction.Over X o

    module For (β : Tail →∙ fiber∙ low)
        {U W : Pointed₀} (g : U →∙ C.next) (m : U →∙ M)
        (r : W →∙ U) (t : W →∙ Tail) where
      module R = ProbeResidualSpace.Over.From X o Tail (isConnectedSubtr 61 1 connected) β
        using (Z; connected; onto; ρ; σ)
      Compare = cut ∘∙ (g ∘∙ r) ≡ β ∘∙ t
      rotation : Compare → typ W → typ M
      rotation p w = snd (fst (R.onto (fst g (fst r w)) (fst t w) (cong (λ h → fst h w) p)))
      open A.On g m using (shift)
      module Given (p : Compare) (a : Σ[ s ∈ R.Z ] R.σ s ≡ pt C.next) (v : W →∙ M)
        (eq : (w : typ W) → fst v w ≡ ProbeRotationAction.sum (rotation p w) (fst m (fst r w))) where
        private
          abstract
            on-map : (f : C.next →∙ K 59) (w : typ W) →
              fst f (fst shift (fst r w)) ≡ fst f (fst b (fst v w))
            on-map f w = cong (fst f) (cong (λ y → A.rotate y (fst m (fst r w))) (sym (snd data₀))
              ∙ A.action (R.σ s) (rotation p w) (fst m (fst r w))
              ∙ cong (λ n → R.ρ (s , n)) (sym (eq w)))
              ∙ cong (λ t → fst t s)
                (isConnected→∙ {A = R.Z , fst a}
                  {B = typ (K 59) , fst f (R.ρ (fst a , fst v w))}
                  61 0 R.connected (hLevelEM ℤ/2 59)
                  ((λ t → fst f (R.ρ (t , fst v w))) , refl) (const∙ _ _))
              ∙ cong (fst f) (cong (λ y → A.rotate y (fst v w)) (snd a) ∙ A.right (fst v w))
              where
              data₀ : Σ[ d ∈ R.Z × typ M ] R.ρ d ≡ fst g (fst r w)
              data₀ = R.onto (fst g (fst r w)) (fst t w) (cong (λ h → fst h w) p)
              s : R.Z
              s = fst (fst data₀)
        abstract
          restrict : (x : fst (H C.next 59)) → coHomFun∙ 59 (shift ∘∙ r) x ≡
            coHomFun∙ 59 v (coHomFun∙ 59 b x)
          restrict = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
            λ f → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) (funExt (on-map f)))

open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
open import SuspendedProjectiveClass using (K)
import TwentyRelativeStage as Stage
import TwentyRelativeDomain
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (W; to-U; character)

open import ProbeRotationColumns using (M; value)
open import ProbeWideTail using (tail)
open import TwentyRelativeDomain using () renaming (R to row)
import TwentyRelativeColumn
import RestrictRow
import FibreSphereKernel
import ProbeWidePath
import ProbeRotationLift
import ProbeRotationColumns
import ProbeRotationArrival

import ProbeRotationUpstairs
import ProbePlusComparison
import ProbeRotationCalibration as Cal
import ProbeCommonBase
import RelativeThirdCoordinate
import TowerProbeEquations

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y; Choice)

  open ProbeWidePath.Over tower using (β; module Low)
  open Low using (cut; module C)
  open ProbeTailRotation.Over X₃ o₃ using (b)
  open ProbeCommonBase.Over tower using (Common)
  open RelativeThirdCoordinate.Over false X₃ o₃ using (m)
  private
    module E = TwentyRelativeColumn.E using (L; connected; expression; fundamental; reads)
    module T₀ = Stage.At.W.R false X₃ o₃ ready presented 60 (23 , refl) using (module High; boundary)
    module Rot = ProbeRotationColumns.Read C.F.q E.fundamental E.reads using (restrict)
    abstract
      cB : isConnected 3 (typ C.B)
      cB = isConnectedSubtr 3 41 (C.connected (fst ready))
      cC : isConnected 3 (typ Y)
      cC = connected-sigma 3 cB
        (λ x → isConnectedPath 3 (isConnectedSubtr 4 40 E.connected) (fst C.F.q x) (pt E.L))

  Pair : Type
  Pair = Σ[ g ∈ (U⁺ →∙ Y) ] cut ∘∙ (g ∘∙ to-U) ≡ β ∘∙ tail
  LowInput : (U⁺ →∙ Y) → Realization → Type
  LowInput g v = (coHomFun∙ 60 g ∣ m ∣₂ ≡ coHomFun∙ 60 Reading.project TowerProbeEquations.C.augmented) ×
      (∣ fst (v (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46) × (∣ fst (v (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
      × (∣ fst (v (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55) × (∣ fst (v (3 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 60)
  Third = Choice (3 , tt)
  module Column (r : Third) where
    z : Y →∙ K 60
    z = fst r
    module K₀ = FibreSphereKernel.Over.At.Given C.F.q 60 z (E.expression 18 (row 3))
        (cong T₀.High.pull (sym (snd r)) ∙ T₀.boundary ∣ z ∣₂)
        (RestrictRow.AtLayer.on-sphere TwentyRelativeDomain.P 41 18 (row 3) tt)
        using (vanishes)
    module Tail = ProbeTailRotation.Over.At X₃ o₃ β cB cC z K₀.vanishes
      using (Choice; turn; formula; exists; enough; below)
    abstract
      columns : ∣ z ∘∙ b ∣₂ ≡ value
      columns = Rot.restrict z (cong T₀.High.pull (sym (snd r)) ∙ T₀.boundary ∣ z ∣₂)

  module On (w : Pair) (r : Third) where
    g : U⁺ →∙ Y
    g = fst w
    open Column r public using (z; module K₀; columns)
    module D = ProbeRotationLift.Over.For X₃ o₃ β cB cC z K₀.vanishes (g ∘∙ to-U) tail
      using (Aux; enough; exists; read; below)
    Aux : Type
    Aux = D.Aux (snd w)
    abstract
      enough : isConnected 2 Aux
      enough = D.enough (snd w)
    module With (a : Aux) where
      u : W →∙ M
      u = fst (D.read (snd w) a)
      module U = ProbeRotationUpstairs.On u using (adjusted; direction; first; second; third; along)
      module Change = ProbeRotationArrival.Over.Change X₃ o₃ g U.direction using (shift; module Preserves)
      module Preserves = Change.Preserves (ProbePlusComparison.On.base (c , reads))
        U.first U.second U.third using (row₀; row₁; row₂; row₃)
      private
        module Path = ProbeRotationArrival.Over.Change.For.Given X₃ o₃ g U.direction β cB cC z
          K₀.vanishes to-U tail (snd w) a U.adjusted U.along using (arrives)
        module L = ProbeRotationRestriction.Over.For.Given X₃ o₃ β g U.direction to-U tail
          (snd w) (fst a) U.adjusted U.along using (restrict)
      open Change public using (shift)
      Tame : Type
      Tame = Cal.Tame U.adjusted

      result : Tame → Common
      result e = shift , z , (λ x → cong (fst character) (L.restrict x)
            ∙ snd (snd e) (coHomFun∙ 59 b x)) ,
          Cal.On.from U.adjusted e (z ∘∙ b) columns Path.arrives
