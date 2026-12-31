{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryEndpoints where

-- Compare a raised Toda bracket with one on the prescribed
-- representatives. The two inputs used repeatedly are four
-- suspensions of α₁ and of the degree-three map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)

open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open IsGroupHom
open S using (∣_∣₂)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import TernarySplice using (Letters)
open import StableStems.Range using (module Stem)
open import Cubical.Data.Nat using (_+_)

module Change {A B C D : Pointed₀} (f f' : C →∙ D) (g g' : B →∙ C) (h h' : A →∙ B) where
  abstract
    send : ∣ f ∣₂ ≡ ∣ f' ∣₂ → ∣ g ∣₂ ≡ ∣ g' ∣₂ → ∣ h ∣₂ ≡ ∣ h' ∣₂ →
      (x : Toda.Bracket.Classes f g h) → Toda.Bracket.Member f g h x → Toda.Bracket.Member f' g' h' x
    send e p q x m = T.rec T.squash₁ (λ a → subst (λ u → Toda.Bracket.Member f' u h' x) a
      (Natural.SameRightClass.member f' g h h' q x (SameLeftClass.member f f' g h e x m)))
      (Iso.fun S.PathIdTrunc₀Iso p)

module Axis (u : Letters) where
  open Letters u

  private
    up : (k : ℕ) → Stem.Representative 3 k → Stem.Representative 3 (suc k)
    up k = suspMap (Stem.index 3 k)
    E : (k : ℕ) → fst (Stem.G 3 k) → fst (Stem.G 3 (suc k))
    E k = fst (fst (Stem.step 3 k))
  four : (k : ℕ) → Stem.Representative 3 k → Stem.Representative 3 (4 + k)
  four k f = up (3 + k) (up (2 + k) (up (suc k) (up k f)))

  abstract
    four-step : (k : ℕ) → ∣ four k (α k) ∣₂ ≡ ∣ α (4 + k) ∣₂
    four-step k = cong (E (3 + k)) (cong (E (2 + k)) (cong (E (suc k)) (step k)
      ∙ step (suc k)) ∙ step (2 + k)) ∙ step (3 + k)

    eight-step : (k : ℕ) → ∣ four (4 + k) (four k (α k)) ∣₂ ≡ ∣ α (8 + k) ∣₂
    eight-step k = cong (S.map (four (4 + k))) (four-step k) ∙ four-step (4 + k)

four : (n : ℕ) → (S₊∙ (suc n) →∙ S₊∙ (suc n)) → S₊∙ (5 + n) →∙ S₊∙ (5 + n)
four n f = suspMap (3 + n) (suspMap (2 + n) (suspMap (suc n) (suspMap n f)))

abstract
  four-degree : (n : ℕ) → ∣ four n (degree n 3) ∣₂ ≡ ∣ degree (4 + n) 3 ∣₂
  four-degree n = cong (S.map (suspMap {A = S₊∙ (4 + n)} (3 + n)))
    (cong (S.map (suspMap {A = S₊∙ (3 + n)} (2 + n)))
      (cong (S.map (suspMap {A = S₊∙ (2 + n)} (suc n))) (suspended-degree-class n 3)
        ∙ suspended-degree-class (suc n) 3) ∙ suspended-degree-class (2 + n) 3)
    ∙ suspended-degree-class (3 + n) 3

  eight-degree : (n : ℕ) → ∣ four (4 + n) (four n (degree n 3)) ∣₂ ≡ ∣ degree (8 + n) 3 ∣₂
  eight-degree n = cong (S.map (four (4 + n))) (four-degree n) ∙ four-degree (4 + n)
