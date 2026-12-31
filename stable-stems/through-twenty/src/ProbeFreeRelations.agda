{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeRelations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂; squash₂)
open IsGroupHom

-- A vanishing cycle on the free fibre determines both low
-- observations after restriction to the actual probe.
import Cubical.Foundations.HLevels
open import ProbeFreeDomain using (B; L; ix; iv; iz; insert)
open import ProbeLowWords using (u51; u53)
open import ProbeLowWordsFour using (closed₄; module Four)
open import ProbeLowRestrictions using (detect-x; detect-v)
open import ProbeFreeAxes using (a; b; module Pull)
open import BinarySubspace using (has)
import ProbeFreeFibre

module Over (D : Pointed₀) (c : isConnected 61 (typ D))
  (f : B →∙ Product∙ (K 55) D) where
  private module A = ProbeFreeFibre.Over D c f
  open A using (F; p; q)

  module Given (on-z : ∣ q ∘∙ iz ∣₂ ≡ SqRed⁺ 53 2 u53)
      (on-v : ∣ q ∘∙ iv ∣₂ ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)) where
    private module G = A.Given on-z on-v
    private
      module P = AbGroupStr (snd (H B 58))
      module J = AbGroupStr (snd (H F 58))
      module W = AbGroupStr (snd (H (K 51) 58))
      d₁ : {Y : Pointed₀} → fst (H Y 53) → fst (H Y 56)
      d₁ u = SqRed⁺ 54 2 (SqRed⁺ 53 1 u)
      d₂ : {Y : Pointed₀} → fst (H Y 53) → fst (H Y 58)
      d₂ u = SqRed⁺ 54 4 (SqRed⁺ 53 1 u)
      read = coHomHom∙ {G = ℤ/2} 58 p
      rv = coHomHom∙ {G = ℤ/2} 58 iv

      abstract
        natural : {Y : Pointed₀} (j : Y →∙ B) (x : fst (H B 53)) →
          coHomFun∙ 56 j (d₁ x) ≡ d₁ (coHomFun∙ 53 j x)
        natural j x = SqRed⁺-natural 54 2 j (SqRed⁺ 53 1 x)
          ∙ cong (SqRed⁺ 54 2) (SqRed⁺-natural 53 1 j x)
        following : {Y : Pointed₀} (j : Y →∙ B) (x : fst (H B 53)) →
          coHomFun∙ 58 j (d₂ x) ≡ d₂ (coHomFun∙ 53 j x)
        following j x = SqRed⁺-natural 54 4 j (SqRed⁺ 53 1 x)
          ∙ cong (SqRed⁺ 54 4) (SqRed⁺-natural 53 1 j x)

        vanish : (x : fst (H B 53)) → d₁ (coHomFun∙ 53 p x) ≡ 0ₕ∙ 56 →
          d₁ x ≡ 0ₕ∙ 56
        vanish x e = G.exclude₁ (d₁ x) (coHomFun∙ 53 iz x) (natural iz x) (natural p x ∙ e)

        on-v₂ : (x : fst (H B 53)) (z : fst (H B 55)) → coHomFun∙ 53 iv x ≡ 0ₕ∙ 53 →
          SqRed⁺ 55 3 (coHomFun∙ 55 p z) J.+ d₂ (coHomFun∙ 53 p x) ≡ 0ₕ∙ 58 →
          has Four.B.line (coHomFun∙ 55 iv z)
        on-v₂ x z d e = closed₄ (coHomFun∙ 55 iv z)
          (sym (SqRed⁺-natural 55 3 iv z) ∙ sym (W.+IdR _) ∙ cong (fst rv (SqRed⁺ 55 3 z) W.+_) (sym low)
            ∙ sym (pres· (snd rv) (SqRed⁺ 55 3 z) (d₂ x))
            ∙ G.exclude₂ (SqRed⁺ 55 3 z P.+ d₂ x) (pres· (snd read) (SqRed⁺ 55 3 z) (d₂ x)
              ∙ cong₂ J._+_ (SqRed⁺-natural 55 3 p z) (following p x) ∙ e))
          where
          low : fst rv (d₂ x) ≡ 0ₕ∙ 58
          low = following iv x ∙ cong d₂ d
            ∙ pres1 (snd (compGroupHom (SqRed⁺Hom {A = K 51} 53 1) (SqRed⁺Hom {A = K 51} 54 4)))

    module On (U : Pointed₀) (h : U →∙ L) (y : U →∙ F) (e : p ∘∙ y ≡ insert ∘∙ h)
      (m : fst (H U 55))
      (ua : coHomFun∙ 55 (insert ∘∙ h) a ≡ m)
      (ub : coHomFun∙ 55 (insert ∘∙ h) b ≡ m) where
      module R = Pull U h m ua ub
      Result : fst (H F 53) → fst (H F 55) → Type
      Result s t = (coHomFun∙ 53 y s ≡ 0ₕ∙ 53) × has R.T₀.line (coHomFun∙ 55 y t)

      abstract
        read-out : (s : fst (H F 53)) (t : fst (H F 55))
          → d₁ s ≡ 0ₕ∙ 56 → SqRed⁺ 55 3 t J.+ d₂ s ≡ 0ₕ∙ 58 → Result s t
        read-out s t r l = T.rec2 (Cubical.Foundations.HLevels.isProp× (squash₂ _ _) T.squash₁)
          (λ { (x , a) (z , b) → step x z a b }) (A.lift₁ s) (G.lift₂ t)
          where
          step : (x : fst (H B 53)) (z : fst (H B 55)) → coHomFun∙ 53 p x ≡ s →
            coHomFun∙ 55 p z ≡ t → Result s t
          step x z a b =
            (cong (coHomFun∙ 53 y) (sym a) ∙ Functor.compose ℤ/2 53 y p x
             ∙ cong (λ j → coHomFun∙ 53 j x) e ∙ R.zero-on x (off ix detect-x) vx) ,
            subst (has R.T₀.line)
              (cong (λ j → coHomFun∙ 55 j z) (sym e) ∙ sym (Functor.compose ℤ/2 55 y p z)
                ∙ cong (coHomFun∙ 55 y) b)
              (R.line z (on-v₂ x z vx (cong₂ J._+_ (cong (SqRed⁺ 55 3) b) (cong d₂ a) ∙ l)))
            where
            off : {V : Pointed₀} (j : V →∙ B) (det : (u : fst (H V 53)) → d₁ u ≡ 0ₕ∙ 56 → u ≡ 0ₕ∙ 53)
                → coHomFun∙ 53 j x ≡ 0ₕ∙ 53
            off j det = det _ (sym (natural j x) ∙ cong (coHomFun∙ 56 j) (vanish x (cong d₁ a ∙ r))
              ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 56 j)))
            vx : coHomFun∙ 53 iv x ≡ 0ₕ∙ 53
            vx = off iv detect-v
