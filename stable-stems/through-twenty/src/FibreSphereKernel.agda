{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FibreSphereKernel where

-- A transgressing class vanishes on the spherical kernel of the
-- projection whenever the transgression vanishes on spheres.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
open import LoopFiberBoundary using (proj; δ; sequence)
open import MarkedAdjointBoundary using (boundary)
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Cell
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import LoopIncidence
open ST using (∣_∣₂)

module Over {X L : Pointed₀} (q : X →∙ L) (n : ℕ) where
  S = S₊∙ n
  F = fiber∙ q
  z = proj q
  private module U = LES.Suspension ℤ/2

  module At (b : F →∙ EM∙ ℤ/2 n) (db : coHomRed (suc n) ℤ/2 L) where
    Incident = coHomFun∙ (suc n) (Cell.Evaluation.evaluation q) db
      ≡ fst (LES.Sequence.connecting z ℤ/2 n) ∣ b ∣₂
    Test = (v : Susp∙ (typ S) →∙ L) → coHomFun∙ (suc n) v db ≡ 0ₕ∙ _

    module Given (e : Incident) (off : Test) where
      private
        module Along (u : S →∙ Ω L) where
          rev : S →∙ Ω L
          rev = (λ x → sym (fst u x)) , cong sym (snd u)
          v = Iso.fun ΩSuspAdjointIso rev
          module I = LoopIncidence.Along {U = S} q v using (reads)
          abstract
            read : ∣ b ∘∙ (δ q ∘∙ u) ∣₂ ≡ 0ₕ∙ n
            read = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n) (funExt λ x →
              cong (fst b) (ΣPathP (refl , sym (symDistr (fst rev x) (sym (snd q)))))))
              ∙ cong (λ θ → ∣ b ∘∙ (boundary q ∘∙ θ) ∣₂) (sym (Iso.ret ΩSuspAdjointIso rev))
              ∙ U.up-injective n {A = S} (I.reads n ∣ b ∣₂ db e ∙ off v ∙ sym (IsGroupHom.pres1 (snd (U.up n {A = S}))))

        use : (w : S →∙ F) → z ∘∙ w ≡ const∙ _ _ → ∣ b ∘∙ w ∣₂ ≡ 0ₕ∙ n
        use w h = cong (λ θ → ∣ b ∘∙ θ ∣₂) (sym P.lift-square
          ∙ cong (proj z ∘∙_) (sym (Iso.sec (pre∘∙equiv r) P.pointed-lift))
          ∙ sym (∘∙-assoc (proj z) (≃∙map r) u) ∙ cong (_∘∙ u) (snd (sequence q)))
          ∙ Along.read u
          where
          module P = PointedLift z w h
          r = fst (sequence q)
          u : S →∙ Ω L
          u = ≃∙map (invEquiv∙ r) ∘∙ P.pointed-lift

      abstract
        vanishes : (w : S →∙ F) → ∣ z ∘∙ w ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ b ∘∙ w ∣₂ ≡ 0ₕ∙ n
        vanishes w h = T.rec (ST.squash₂ _ _) (use w) (Iso.fun ST.PathIdTrunc₀Iso h)
