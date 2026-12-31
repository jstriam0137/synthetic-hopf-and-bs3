{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedProbeLine where

-- The marked double-loop line agrees with its Steenrod coordinates.
-- The choice is made on the universal domain, before pulling back.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
open import MarkedSecondLayer using (K; H; L; trim; tail)
open import MarkedHighNull using (B)
open import MarkedAdjointBoundary using (adj; post; Σ₊)
open import MarkedProbeRows using (b; target)
open import ProbeComparisonAxis using (d)
open ST using (∣_∣₂)

module S = Suspension ℤ/2
Index = Fin 8
top : Index → Fin 11
top i = (3 + fst i) , snd i

coord : (i : Index) → L →∙ K (suc (d (3 + fst i)))
coord i = (λ x → x (top i)) , refl

module Read {X : Pointed₀} (p : X →∙ L) (j : Σ₊ B →∙ X) where
  line = trim ∘∙ (Ω→ p ∘∙ adj j)

  Test : Type
  Test = (i : Index) → ∣ (coord i ∘∙ p) ∘∙ j ∣₂ ≡
    fst (S.up (d (3 + fst i)) {A = B}) ∣ b (3 + fst i) ∣₂

  private
    Slot : Index → Type
    Slot i = (coord i ∘∙ p) ∘∙ j ≡ cup-suspend (d (3 + fst i)) (b (3 + fst i))

    representative : Iso.fun ΩSuspAdjointIso target ≡
      ((λ x i → fst (cup-suspend (d (3 + fst i)) (b (3 + fst i))) x) , refl)
    fst (representative i) north = pt H
    fst (representative i) south = pt H
    fst (representative i) (merid y j) = fst target y j
    snd (representative i) = refl

    extract : ((i : Index) → Slot i) → Iso.fun ΩSuspAdjointIso target ≡ tail ∘∙ (p ∘∙ j)
    extract a = representative ∙ sym family
      where
      family : (tail ∘∙ (p ∘∙ j)) ≡
        ((λ x i → fst (cup-suspend (d (3 + fst i)) (b (3 + fst i))) x) , refl)
      family = sym (∘∙-assoc tail p j) ∙ assembled
        where
        assembled : (tail ∘∙ p) ∘∙ j ≡
          ((λ x i → fst (cup-suspend (d (3 + fst i)) (b (3 + fst i))) x) , refl)
        fst (assembled r) x i = fst (a i r) x
        snd (assembled r) t i = snd (a i r) t

    assemble : ((i : Index) → Slot i) → target ≡ line
    assemble a = sym (Iso.ret ΩSuspAdjointIso target)
      ∙ cong adj (extract a)
      ∙ post (p ∘∙ j) tail
      ∙ cong₂ _∘∙_ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ y → sym (doubleCompPath-filler refl (cong (fst tail) y) refl))) (post j p)

  abstract
    exists : Test → T.∥ target ≡ line ∥₁
    exists f = T.map assemble (finite-choice Slot (λ i →
      Iso.fun ST.PathIdTrunc₀Iso (f i ∙ sym (cup-suspension-standard (d (3 + fst i)) ∣ b (3 + fst i) ∣₂))))
