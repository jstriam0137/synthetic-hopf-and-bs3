{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsFreeStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ≤-refl; ≤-sucℕ; suc-≤-suc; ≤-+ˡ; pred-≤-pred)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΠ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; coHom≅coHomRed; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; module Stage)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤; module StageConnectivity)
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as HF
import HopfInvariantOne.Geometry.FiniteAdamsObservations as Select
import HopfInvariantOne.Geometry.AdamsStageFiniteKernel as FiberKernel
import HopfInvariantOne.Geometry.StableEMLayerCoordinates as Coordinates
import HopfInvariantOne.Serre.ConnectedLifting as CL

FiniteWindow : (a w : ℕ) → Pointed₀ → Type₀
FiniteWindow a w X = (r : ℕ) → r ≤ w → isFinSet (coHomRed (a + r) ℤ/2 X)

AtDegree : (k : ℕ) → isFinSet (Fin k)
AtDegree k = k , PT.∣ invEquiv (SumFin≃Fin k) ∣₁

module At (k w : ℕ) (room : w ≤ k) (X : Pointed₀)
  (connected : isConnected (3 + k) (typ X)) (finite : FiniteWindow (2 + k) w X) where
  a = 2 + k
  private
    Offsets = Fin (suc w)
    degree : Offsets → ℕ
    degree i = a + i .fst
    fin : (i : Offsets) → isFinSet (coHomRed (degree i) ℤ/2 X)
    fin i = finite (i .fst) (pred-≤-pred (<ᵗ→< (i .snd)))
  module O = Select.At X Offsets degree (AtDegree (suc w)) fin using (Selection; choose)
  module Chosen (choice : O.Selection) where
    module Obs = O.Selection choice using (L; observations; slot; kills)
    module S = Stage Obs.observations using (next; projection)
    minimum : (j : Fin (EMCoordinates.count Obs.L)) → a ≤ EMCoordinates.degree Obs.L j
    minimum j = ≤SumLeft
    private
      weak = connected-type-≤ a (suc a) ≤-sucℕ connected
      simple : (j : Fin (EMCoordinates.count Obs.L)) → 2 ≤ EMCoordinates.degree Obs.L j
      simple j = ≤-trans (k , +-comm k 2) (minimum j)
      module P = Coordinates.Layer Obs.observations (suc k) (suc k) (suc k) weak minimum minimum simple minimum using (module In; layer)
    abstract
      next-connected : isConnected a (typ S.next)
      next-connected = StageConnectivity.next-connected Obs.observations a weak minimum
    Killed : ℕ → Type₀
    Killed d = (x : coHomRed d ℤ/2 X) → coHomFun∙ d S.projection x ≡ 0ₕ∙ d
    kills : (r : ℕ) (within : r ≤ w) → Killed (a + r)
    kills r within = Obs.kills (r , <→<ᵗ (suc-≤-suc within))
    private
      bottom : (x : coHomRed (suc k) ℤ/2 X) → x ≡ 0ₕ∙ (suc k)
      bottom = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) (funExt
        (Iso.inv (CL.Sections.evaluation-iso X (2 + k) connected (λ x → f .fst x ≡ pt (EM∙ ℤ/2 (suc k)))
          (λ x → isOfHLevelPath' (2 + k) (hLevelEM ℤ/2 (suc k)) _ _)) (f .snd)))))
      preceding : (r : ℕ) → r ≤ w → Killed (suc k + r)
      preceding zero within = subst Killed (sym (+-zero (suc k))) (λ x →
        cong (coHomFun∙ (suc k) S.projection) (bottom x) ∙ IsGroupHom.pres1 (coHomHom∙ (suc k) S.projection .snd))
      preceding (suc r) within = subst Killed (sym (+-suc (suc k) r)) (kills r (≤-trans ≤-sucℕ within))
    kills-preceding : (r : ℕ) → r ≤ w → Killed (suc k + r)
    kills-preceding = preceding
    module Layer (r : ℕ) (within : r ≤ w) where
      d = a + r
      inside : d ≤ suc k + suc k
      inside = subst (d ≤_) (sym (+-suc (suc k) k)) (≤-+ˡ {k = a} (≤-trans within room))
      stable : d < a + a
      stable = ≤-trans (suc-≤-suc inside) (≤-+ˡ {k = a} ≤-sucℕ)
      private
        module C = P.In ℤ/2 d stable inside using (equivalence)
        factor : (j : Fin (EMCoordinates.count Obs.L)) → isFinSet (coHomRed d ℤ/2 (EM∙ ℤ/2 (EMCoordinates.degree Obs.L j)))
        factor j = EquivPresIsFinSet (coHom≅coHomRed (suc k + r) ℤ/2 _ .fst) (HF.single (suc k + Obs.slot j .fst) d)
      finite-layer : isFinSet (coHomRed d ℤ/2 P.layer)
      finite-layer = EquivPresIsFinSet (C.equivalence .fst) (isFinSetΠ (_ , AtDegree _) (λ j → _ , factor j))
      module Kernel = FiberKernel.At.Zero S.projection (suc k + r) (preceding r within) using (equivalence; finite)
    abstract
      next-finite : FiniteWindow (suc k) w S.next
      next-finite r within = Layer.Kernel.finite r within (Layer.finite-layer r within) (finite r within)
