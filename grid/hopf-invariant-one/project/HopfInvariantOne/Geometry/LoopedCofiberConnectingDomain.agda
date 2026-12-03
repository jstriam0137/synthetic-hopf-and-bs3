{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberConnectingDomain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedSuspensionOrder as O
import HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality as Nat
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map

private
  S : Pointed₀ → Pointed₀
  S X = Susp∙ (typ X)
  sf : {X Y : Pointed₀} → (X →∙ Y) → S X →∙ S Y
  sf f = suspFun∙ (f .fst)
  together : {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) → sf f ∘∙ sf g ≡ sf (f ∘∙ g)
  together f g = sym (ΣPathP (suspFunComp (f .fst) (g .fst) , rUnit refl))

module At {A B U V : Pointed₀} (p : A →∙ B) (q : U →∙ V) (r : ℕ)
  (a : A →∙ (Ω^ r) U) (b : B →∙ (Ω^ r) V) (e : Ω^→ r q ∘∙ a ≡ b ∘∙ p) where
  private
    module M = Map.Square p q r a b e using (on-cofiber; into-coherent; suspended)
    module T = Map.Target q r using (back; domain-back; back-connecting; domain-agrees)
    δ = Cof.connecting∙ (p .fst)
    δ' = Cof.connecting∙ (q .fst)
    δΩ = Cof.connecting∙ (Ω^→ r q .fst)
    δL = Cof.connecting∙ (L.loopArrow r q .fst)
    s : {X Y : Pointed₀} → (X →∙ Y) → L.suspendObject r X →∙ L.suspendObject r Y
    s = L.suspendArrow r
  domain : A →∙ L.loopObject r U
  domain = Map.object-back r U ∘∙ a
  entry = sf domain ∘∙ δ
  factor = sf (L.iterated-counit r U) ∘∙ O.order r (L.loopObject r U)
  private
    inner : δL ∘∙ M.into-coherent ≡ entry
    inner = sym (∘∙-assoc δL T.back M.on-cofiber) ∙ cong (_∘∙ M.on-cofiber) T.back-connecting
      ∙ ∘∙-assoc (sf T.domain-back) δΩ M.on-cofiber
      ∙ cong (sf T.domain-back ∘∙_) (Cof.connecting-natural∙ (p .fst) (Ω^→ r q .fst) (a .fst) (b .fst) (λ x i → e (~ i) .fst x))
      ∙ sym (∘∙-assoc (sf T.domain-back) (sf a) δ)
      ∙ cong (_∘∙ δ) (together T.domain-back a ∙ cong (λ h → sf (h ∘∙ a)) T.domain-agrees)
  abstract
    connecting-square : δ' ∘∙ M.suspended ≡ factor ∘∙ s entry
    connecting-square = sym (∘∙-assoc δ' (L.omega r q) (s M.into-coherent))
      ∙ cong (_∘∙ s M.into-coherent) (O.square r q) ∙ ∘∙-assoc factor (s δL) (s M.into-coherent)
      ∙ cong (factor ∘∙_) (sym (Nat.suspend-comp r δL M.into-coherent) ∙ cong s inner)
