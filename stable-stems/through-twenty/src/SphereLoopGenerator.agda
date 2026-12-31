{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SphereLoopGenerator where

-- The adjoint of the identity generates the bottom homotopy
-- group of ΩSⁿ. Precomposition by a suspended map becomes
-- double suspension under this identification.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
open import PrimaryVanishing using (Free)
import StemSeven.EtaPre as Pre
import AdditiveAdjunction
import EtaAdjointBoundary

abstract
  free : (n k : ℕ) → Free (suc k) (π'Gr n (S₊∙ (suc n)))
  free n k x e = isoFunInjective (fst (πₙ'Sⁿ≅ℤ n)) x (1π' (suc n))
    (·lCancel a (fst integer x) (fst integer (1π' (suc n)))
      (ℤ·≡· a (fst integer x) ∙ sym (homPresℤ· integer x a)
        ∙ cong (fst integer) (e ∙ sym (rUnitℤ· (π'Gr n (S₊∙ (suc n))) a))
        ∙ homPresℤ· integer (1π' (suc n)) a ∙ sym (ℤ·≡· a (fst integer (1π' (suc n)))))
      (λ q → snotz (cong abs q)))
    where
    a : ℤ
    a = pos (suc k)
    integer : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr n (S₊∙ (suc n))) ℤGroup
    integer = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)

module At (n : ℕ) where
  X = S₊∙ (suc (suc (suc n)))
  H = π'Gr (suc n) (Ω X)
  module A = AdditiveAdjunction.On.At X
  d = GroupIso→GroupHom (A.adj (suc n))
  unit = fst d ∣ idfun∙ X ∣₂

  abstract
    generates : (y : fst H) → Σ[ k ∈ ℤ ] y ≡ k ℤ[ H ]· unit
    generates y = k , sym (Iso.sec (fst (A.adj (suc n))) y)
      ∙ cong (fst d) e ∙ homPresℤ· d ∣ idfun∙ X ∣₂ k
      where
      z : fst (π'Gr (suc (suc n)) X)
      z = Iso.inv (fst (A.adj (suc n))) y
      k : ℤ
      k = fst (πₙ'Sⁿ-gen-by-idfun (suc (suc n)) z)
      e : z ≡ k ℤ[ π'Gr (suc (suc n)) X ]· ∣ idfun∙ X ∣₂
      e = snd (πₙ'Sⁿ-gen-by-idfun (suc (suc n)) z)

    evaluates : {m : ℕ} (w : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
      fst (Pre.With.At.by w (Ω X)) unit ≡
      Iso.fun (fst (A.adj (suc m))) ∣ suspMap (suc m) (suspMap m w) ∣₂
    evaluates {m} w = sym (EtaAdjointBoundary.With.down (suspMap m w) X ∣ idfun∙ X ∣₂)
      ∙ cong (Iso.fun (fst (A.adj (suc m)))) (cong ∣_∣₂ (∘∙-idʳ _))
