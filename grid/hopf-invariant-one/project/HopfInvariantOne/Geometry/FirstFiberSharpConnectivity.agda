{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FirstFiberSharpConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
import HopfInvariantOne.Geometry.InitialSphereParityKernel as Kernel
import HopfInvariantOne.Geometry.HomotopyLES as LES
import HopfInvariantOne.Geometry.Degree17FiniteLayerRange as Range
import HopfInvariantOne.Geometry.ConnectivityFromBottomGroup as Raise
open import HopfInvariantOne.Serre.HomotopyVanishing using (connected-homotopy-contractible)

private
  parity-section : (b : Fin 2) → Σ[ z ∈ ℤ ] (Parity.parity .fst z ≡ b)
  parity-section = ℤ/2-elim (pos 0 , refl) (pos 1 , refl)

module At (k : ℕ) where
  private
    module P = Kernel.Sphere (suc k)
    module E = LES.FiberLES P.I.S.q
    module H = AbGroupStr (LES.πAb k P.I.S.next .snd)

    surj : (y : LES.πAb (suc k) P.Y .fst) →
      Σ[ x ∈ LES.πAb (suc k) P.X .fst ] (E.forward (suc k) .fst x ≡ y)
    surj y = (x , isoFunInjective (equivToIso (P.layer-coeff .fst)) _ _
      (P.square x ∙ cong (Parity.parity .fst) (secEq (P.degree .fst) z) ∙ computes))
      where
      z = parity-section (P.layer-coeff .fst .fst y) .fst
      computes = parity-section (P.layer-coeff .fst .fst y) .snd
      x = invEq (P.degree .fst) z

    trivial-sphere = connected-homotopy-contractible P.X (2 + k) (sphereConnected (3 + k))
    zero : (x : LES.πAb k P.I.S.next .fst) → x ≡ H.0g
    zero x = PT.rec (H.is-set _ _) (λ { (y , p) →
      sym p ∙ E.image-forward k y PT.∣ surj y ∣₁ })
      (E.kernel-projection k x (isContr→isProp trivial-sphere _ _))

  bottom-minus-one : isContr (LES.πAb k P.I.S.next .fst)
  bottom-minus-one = H.0g , λ x → sym (zero x)

  connected : isConnected (4 + k) (typ P.I.S.next)
  connected = Raise.raise (2 + k) P.I.S.next (Range.At.connected-first (suc k)) bottom-minus-one
