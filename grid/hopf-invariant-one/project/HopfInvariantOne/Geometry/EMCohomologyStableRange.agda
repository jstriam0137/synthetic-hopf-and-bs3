{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EMCohomologyStableRange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso; toSuspPointed)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ; isConn→isConnSusp)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (standard-loop-equivalence)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (deloop-connected-map)
import HopfInvariantOne.Geometry.ConnectedCohomology as CH

-- The suspension of K(F₂,n) represents K(F₂,n+1) in the Freudenthal range.
module At (k : ℕ) where
  n = suc k
  top = n + n
  A = EM∙ ℤ/2 n
  B = EM∙ ℤ/2 (suc n)
  private
    e = standard-loop-equivalence n
    u = toSuspPointed A

  counit : Susp∙ (typ A) →∙ B
  counit = Iso.fun ΩSuspAdjointIso (≃∙map e)

  private
    square : Ω→ counit ∘∙ u ≡ ≃∙map e
    square = →∙Homogeneous≡ (isHomogeneousPath _ _) refl ∙ Iso.ret ΩSuspAdjointIso (≃∙map e)
    composite : isEquiv ((Ω→ counit ∘∙ u) .fst)
    composite = subst isEquiv (sym (cong fst square)) (e .fst .snd)
    loops : isConnectedFun (suc top) (Ω→ counit .fst)
    loops = isConnectedFunCancel (u .fst) (Ω→ counit .fst) top
      (isConnectedσ k {A = A} (isConnectedEM n))
      (isEquiv→isConnected _ composite (suc top))
    simpleA : isConnected 2 (typ A)
    simpleA = isConnectedSubtr 2 k (subst (λ j → isConnected j (typ A)) (+-comm 2 k) (isConnectedEM n))
    simpleB : isConnected 3 (typ B)
    simpleB = isConnectedSubtr 3 k (subst (λ j → isConnected j (typ B)) (+-comm 3 k) (isConnectedEM (suc n)))

  connected : isConnectedFun (2 + top) (counit .fst)
  connected = deloop-connected-map (suc top) counit (isConn→isConnSusp {A = A} simpleA) simpleB loops

  module Read (d : ℕ) (bound : suc d ≤ top) where
    private
      module P = CH.Pullback ℤ/2 (suc d) counit
        (isConnectedFun≤ (2 + suc d) (2 + top) (counit .fst) (suc-≤-suc (suc-≤-suc bound)) connected)
      s = coHomRedℤ.suspMapIso {G = ℤ/2} (pos d) {A = A}
    equivalence : AbGroupEquiv (coHomRedGr (suc d) ℤ/2 B) (coHomRedGr d ℤ/2 A)
    equivalence = compGroupEquiv P.cohomology-equivalence (GroupIso→GroupEquiv s)
