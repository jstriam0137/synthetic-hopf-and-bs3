{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeEquationReadings where

-- Word expressions for the restrictions used to separate the equations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import TowerProbeEquations using (module I; module C)
open import ProbeTargetCover using (g; t; h)
open import ProbeTargetWords using (s₅; s₈; s₆₂; s₉; s₆₃; s₇₂)
open import ProbeAxesValues using (module Projective; module Third; module Second; u₄₈; u₅₁)
open import TowerProbe using (G; a)
open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)

module Selector (n k : ℕ) (ext : Window.Basis.Extend n k) (λ₀ : Word → Bool) where
  module W = Window n k
  private module A = At W.X
  via = W.extend ext λ₀
  χ = fst via
  module Reader = W.Read χ λ₀ (snd via)
  open Reader public using (accepted; bit)
  abstract
    reads : (fuel : ℕ) (w : Word) (x : fst (H W.X (suc (n + k)))) →
      fst (A.R.embed (suc (n + k))) x ≡ W.R.value w → accepted fuel w → fst χ x ≡ bit fuel w
    reads fuel w x p a = cong (fst χ) (sym (A.retract (n + k) x))
      ∙ cong (fst (W.probe χ)) p ∙ Reader.compute fuel w a

module R = At (K 48)
module V = At (K 51)
module Add = AbGroupStr (snd (H (K 51) 64))
module Mid = AbGroupStr (snd (H (K 51) 60))

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  module L = Third.A.Over c e
  module J′ = Second.A.Over c e
  module M = Projective.A.Over c e

  abstract
    r5 : coHomFun∙ 60 L.u s₅ ≡ (SqRed⁺ 55 5 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
    r5 = SqRed⁺-natural 55 5 L.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 5) (L.primary ∙ Third.base)

    r62 : coHomFun∙ 63 L.u s₆₂ ≡ (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
    r62 = SqRed⁺-natural 57 6 L.u (SqRed⁺ 55 2 ∣ h ∣₂) ∙ cong (SqRed⁺ 57 6) (SqRed⁺-natural 55 2 L.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 2) (L.primary ∙ Third.base))

    v62 : coHomFun∙ 63 J′.u s₆₂ ≡ (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
    v62 = SqRed⁺-natural 57 6 J′.u (SqRed⁺ 55 2 ∣ h ∣₂) ∙ cong (SqRed⁺ 57 6) (SqRed⁺-natural 55 2 J′.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 2) (J′.primary ∙ Second.base))

    p62 : coHomFun∙ 63 M.u s₆₂ ≡ (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 51 4 ∣ a ∣₂)))
    p62 = SqRed⁺-natural 57 6 M.u (SqRed⁺ 55 2 ∣ h ∣₂) ∙ cong (SqRed⁺ 57 6) (SqRed⁺-natural 55 2 M.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 2) (M.primary ∙ Projective.base))

    r8 : coHomFun∙ 63 L.u s₈ ≡ (SqRed⁺ 55 8 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
    r8 = SqRed⁺-natural 55 8 L.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 8) (L.primary ∙ Third.base)

    v8 : coHomFun∙ 63 J′.u s₈ ≡ (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁)))
    v8 = SqRed⁺-natural 55 8 J′.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 8) (J′.primary ∙ Second.base)

    p8 : coHomFun∙ 63 M.u s₈ ≡ (SqRed⁺ 55 8 (SqRed⁺ 51 4 ∣ a ∣₂))
    p8 = SqRed⁺-natural 55 8 M.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 8) (M.primary ∙ Projective.base)

    r63 : coHomFun∙ 64 L.u s₆₃ ≡ (SqRed⁺ 58 6 (SqRed⁺ 55 3 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
    r63 = SqRed⁺-natural 58 6 L.u (SqRed⁺ 55 3 ∣ h ∣₂) ∙ cong (SqRed⁺ 58 6) (SqRed⁺-natural 55 3 L.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 3) (L.primary ∙ Third.base))

    v63 : coHomFun∙ 64 J′.u s₆₃ ≡ (SqRed⁺ 58 6 (SqRed⁺ 55 3 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
    v63 = SqRed⁺-natural 58 6 J′.u (SqRed⁺ 55 3 ∣ h ∣₂) ∙ cong (SqRed⁺ 58 6) (SqRed⁺-natural 55 3 J′.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 3) (J′.primary ∙ Second.base))

    r72 : coHomFun∙ 64 L.u s₇₂ ≡ (SqRed⁺ 57 7 (SqRed⁺ 55 2 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
    r72 = SqRed⁺-natural 57 7 L.u (SqRed⁺ 55 2 ∣ h ∣₂) ∙ cong (SqRed⁺ 57 7) (SqRed⁺-natural 55 2 L.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 2) (L.primary ∙ Third.base))

    v72 : coHomFun∙ 64 J′.u s₇₂ ≡ (SqRed⁺ 57 7 (SqRed⁺ 55 2 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
    v72 = SqRed⁺-natural 57 7 J′.u (SqRed⁺ 55 2 ∣ h ∣₂) ∙ cong (SqRed⁺ 57 7) (SqRed⁺-natural 55 2 J′.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 2) (J′.primary ∙ Second.base))

    r9 : coHomFun∙ 64 L.u s₉ ≡ (SqRed⁺ 55 9 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
    r9 = SqRed⁺-natural 55 9 L.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 9) (L.primary ∙ Third.base)

    v9 : coHomFun∙ 64 J′.u s₉ ≡ (SqRed⁺ 55 9 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁)))
    v9 = SqRed⁺-natural 55 9 J′.u ∣ h ∣₂ ∙ cong (SqRed⁺ 55 9) (J′.primary ∙ Second.base)

    rg : coHomFun∙ 64 L.u ∣ g ∣₂ ≡ (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 51 3 (SqRed⁺ 48 3 u₄₈))))
    rg = L.upper ∙ Third.edge

    vg : coHomFun∙ 64 J′.u ∣ g ∣₂ ≡ (SqRed⁺ 62 2 (SqRed⁺ 61 1 (SqRed⁺ 54 7 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁))))) Add.+ (SqRed⁺ 56 8 (SqRed⁺ 52 4 (SqRed⁺ 51 1 u₅₁)))
    vg = J′.upper ∙ Second.edge

    rt : coHomFun∙ 64 L.u ∣ t ∣₂ ≡ (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 51 3 (SqRed⁺ 48 3 u₄₈))))
    rt = L.last ∙ cong (SqRed⁺ 60 4) Third.main

    vt : coHomFun∙ 64 J′.u ∣ t ∣₂ ≡ (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁)))) Add.+ (SqRed⁺ 60 4 (SqRed⁺ 52 8 (SqRed⁺ 51 1 u₅₁)))
    vt = J′.last ∙ cong (SqRed⁺ 60 4) Second.main ∙ pres· (snd (SqRed⁺Hom {A = K 51} 60 4))
      (SqRed⁺ 54 6 (SqRed⁺ 52 2 Second.y)) (SqRed⁺ 52 8 Second.y)
