{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeFifthRule where

-- With the two low terms zero, the sixth relation determines Sq¹
-- of the fifth reading from the fourth square of the third.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import AdamsStage using (Spots; module State)
open import TwentyRelativeDomain using (Q; test)
open import TwentyRelativeStage using (module M)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import RelativeFifthEvaluation
import RelativeFifthRow

module On (U : Pointed₀) where
  private module A = RelativeFifthRow.On U
  module V = AbGroupStr (snd (H U 64))

  private
    abstract
      final : (z : fst (H U 60)) (x : fst (H U 63)) →
        A.upper (A.values (0ₕ∙ 46) (0ₕ∙ 55) z x) ≡ V.0g → SqRed⁺ 63 1 x ≡ SqRed⁺ 60 4 z
      final z x p = sym (V.+IdR _) ∙ cong (a V.+_) (sym (At.red-two U 64 b))
        ∙ V.+Assoc a b b ∙ cong (V._+ b) close ∙ V.+IdL b
        where
        a b : fst (H U 64)
        a = SqRed⁺ 63 1 x
        b = SqRed⁺ 60 4 z
        drop : (d i : ℕ) {y : fst (H U d)} → y ≡ 0ₕ∙ d → SqRed⁺ d i y ≡ 0ₕ∙ (d + i)
        drop d i q = cong (SqRed⁺ d i) q ∙ pres1 (snd (SqRed⁺Hom {A = U} d i))
        merge : {u v : fst (H U 64)} → u ≡ V.0g → v ≡ V.0g → u V.+ v ≡ V.0g
        merge r s = cong₂ V._+_ r s ∙ V.+IdL _
        close : a V.+ b ≡ V.0g
        close = cong (a V.+_) (sym (V.+IdR b) ∙ cong (b V.+_) (sym
          (merge (drop 58 6 (drop 56 2 (drop 55 1 refl))) (merge (drop 56 8 (drop 55 1 refl))
            (merge (drop 52 12 (drop 46 6 refl)) (drop 49 15 (drop 46 3 refl))))))) ∙ p

  module At-map (Y : Pointed₀) (o : Spots Q 41 Y) where
    module S = State Q 41 Y o
    private module N = Functor ℤ/2 64
    Tgt : Type
    Tgt = fst (S.read 22) (M.expression 22 test) ≡ 0ₕ∙ 64

    abstract
      law : Tgt → (g : U →∙ Y) →
        ∣ o (0 , tt) ∘∙ g ∣₂ ≡ 0ₕ∙ 46 → ∣ o (2 , tt) ∘∙ g ∣₂ ≡ 0ₕ∙ 55 →
        SqRed⁺ 63 1 ∣ o (5 , tt) ∘∙ g ∣₂ ≡ SqRed⁺ 60 4 ∣ o (3 , tt) ∘∙ g ∣₂
      law relation g e₀ e₂ = final ∣ o (3 , tt) ∘∙ g ∣₂ ∣ o (5 , tt) ∘∙ g ∣₂
        (sym (cong A.upper values)
          ∙ sym E.reads ∙ sym (N.compose g S.S.q (M.expression 22 test))
          ∙ cong (coHomFun∙ 64 g) relation ∙ pres1 (snd (coHomHom∙ 64 g)))
        where
        f : U →∙ M.L
        f = S.S.q ∘∙ g
        module E = RelativeFifthEvaluation.On f
        values : E.pull ≡ A.values (0ₕ∙ 46) (0ₕ∙ 55) ∣ o (3 , tt) ∘∙ g ∣₂ ∣ o (5 , tt) ∘∙ g ∣₂
        values i = A.values
          ((cong (coHomFun∙ 46 f) (M.reads (0 , tt))
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (0 , tt) ∘∙ g} (isHomogeneousEM {G = ℤ/2} 46) refl) ∙ e₀) i)
          ((cong (coHomFun∙ 55 f) (M.reads (2 , tt))
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (2 , tt) ∘∙ g} (isHomogeneousEM {G = ℤ/2} 55) refl) ∙ e₂) i)
          ((cong (coHomFun∙ 60 f) (M.reads (3 , tt))
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (3 , tt) ∘∙ g} (isHomogeneousEM {G = ℤ/2} 60) refl)) i)
          ((cong (coHomFun∙ 63 f) (M.reads (5 , tt))
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (5 , tt) ∘∙ g} (isHomogeneousEM {G = ℤ/2} 63) refl)) i)
