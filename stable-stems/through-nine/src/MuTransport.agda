{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuTransport where

-- Bring both the bottom of the extension and the top of the
-- coextension to the degree-eight cone on S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun; suspFunComp)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Third using (generator; third-stem; third-stem-at-one)
open import LowMooreAdjoint using (s)
open import LowMooreSource using (ν₅; mark₅; Coextension)
open import MuSuspension using (Comparison₈; X; ι; module M)
open import SuspendedClasses using (pointed)
import StemSeven.EtaPre as Pre
import MuDetectDegree as D

private
  ν₆ = suspMap 7 ν₅
  E = suspMapπ'Hom {A = S₊∙ 5} 7
  E′ = suspMapπ'Hom {A = S₊∙ 6} 8
  E″ = suspMapπ'Hom {A = S₊∙ 7} 9
  Z = Ω (S₊∙ 5)
  connected = isConnectedPath 3 (isConnectedSubtr 4 2 (sphereConnected 5)) (pt (S₊∙ 5)) (pt (S₊∙ 5))

ν₇ : S₊∙ 10 →∙ S₊∙ 7
ν₇ = suspMap 8 ν₆

abstract
  order : ∣ suspMap 9 ν₇ ∣₂ ≡ D.With.mark (third-stem 3)
  order = cong (fst E″) (cong (fst E′) (cong (fst E) mark₅
      ∙ homPresℤ· E ∣ generator 0 ∣₂ (pos 9))
      ∙ homPresℤ· E′ ∣ generator 1 ∣₂ (pos 9))
    ∙ homPresℤ· E″ ∣ generator 2 ∣₂ (pos 9)
    ∙ cong (pos 9 ℤ[ D.Y ]·_) (sym (third-stem-at-one 3))

module With (e : Comparison₈) (c : Coextension) where
  private
    module C = Comparison₈ e
    open Coextension c
    eq = fst C.equiv
    forward = ≃∙map C.equiv
    back = ≃∙map (invEquiv∙ C.equiv)

  w : S₊∙ 11 →∙ M.M
  w = forward ∘∙ s (s v)

  transport-map : (X →∙ Z) → M.M →∙ Z
  transport-map a = a ∘∙ back

  abstract
    bottom : (a : X →∙ Z) → ∣ transport-map a ∘∙ M.bottom ∣₂ ≡ ∣ a ∘∙ ι ∣₂
    bottom a = pointed connected _ _ (funExt λ x → cong (fst a)
      (cong (invEq eq) (sym (C.bottom x)) ∙ retEq eq (fst ι x)))

    through : (a : X →∙ Z) → ∣ transport-map a ∘∙ w ∣₂ ≡ ∣ a ∘∙ s (s v) ∣₂
    through a = pointed connected _ _ (funExt λ x →
      cong (fst a) (retEq eq (fst (s (s v)) x)))

    top : ∣ M.top ∘∙ w ∣₂ ≡ ∣ suspMap 9 ν₇ ∣₂
    top = pointed (isConnectedSubtr 3 6 (sphereConnected 8)) _ _
      (funExt (λ x → C.top (fst (s (s v)) x))
      ∙ sym (suspFunComp (fst (s LowMooreSource.top)) (fst (s v)))
      ∙ cong suspFun (sym (suspFunComp (fst LowMooreSource.top) (fst v)))
      ∙ cong (λ z → suspFun (suspFun (fst z))) lift-v
      ∙ cong suspFun (cong fst (Pre.With.to-normal ν₆))
      ∙ cong fst (Pre.With.to-normal ν₇))
