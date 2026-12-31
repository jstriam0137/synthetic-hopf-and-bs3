{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeMatrix where

-- Pair these coordinates against the equation columns. In degree
-- 64 the two rows (11,5) and (9,3,1) share a single pivot.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open IsGroupHom

open import TowerProbeEquations using (target; module I; module C)
open import ProbeTargetCover using (g; t)
open import ProbeTargetWords using (s₅; s₈; s₆₂; s₉; s₆₃; s₇₂)
open import ProbeAxesValues using (u₄₈; u₅₁)
open import TowerProbe using (G)
open import ProbeEquationReadings using (module Selector; module On; module R; module V)
open import SteenrodCoefficient using (module Window; module B)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)

module R60 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
    (ext : Window.Basis.Extend 47 12) (w : Word → Bool) where
  module A = On c e
  module X = Selector 47 12 ext w
  row : AbGroupHom (H target 60) Scalars
  row = compGroupHom (coHomHom∙ 60 A.L.u) X.χ
  abstract
    on5 : fst row s₅ ≡ X.bit 10 (5 ∷ 4 ∷ 3 ∷ [])
    on5 = cong (fst X.χ) A.r5
      ∙ X.reads 10 (5 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 55 5 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
        (R.R.word-agrees 48 (5 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

module R63 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
    (ext : Window.Basis.Extend 47 15) (w : Word → Bool) where
  module A = On c e
  module X = Selector 47 15 ext w
  row : AbGroupHom (H target 63) Scalars
  row = compGroupHom (coHomHom∙ 63 A.L.u) X.χ
  abstract
    on62 : fst row s₆₂ ≡ X.bit 10 (6 ∷ 2 ∷ 4 ∷ 3 ∷ [])
    on62 = cong (fst X.χ) A.r62
      ∙ X.reads 10 (6 ∷ 2 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
        (R.R.word-agrees 48 (6 ∷ 2 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

    on8 : fst row s₈ ≡ X.bit 10 (8 ∷ 4 ∷ 3 ∷ [])
    on8 = cong (fst X.χ) A.r8
      ∙ X.reads 10 (8 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 55 8 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
        (R.R.word-agrees 48 (8 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

module R64 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
    (ext : Window.Basis.Extend 47 16) (w : Word → Bool) where
  module A = On c e
  module X = Selector 47 16 ext w
  row : AbGroupHom (H target 64) Scalars
  row = compGroupHom (coHomHom∙ 64 A.L.u) X.χ
  abstract
    on63 : fst row s₆₃ ≡ X.bit 10 (6 ∷ 3 ∷ 4 ∷ 3 ∷ [])
    on63 = cong (fst X.χ) A.r63
      ∙ X.reads 10 (6 ∷ 3 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 58 6 (SqRed⁺ 55 3 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
        (R.R.word-agrees 48 (6 ∷ 3 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

    on72 : fst row s₇₂ ≡ X.bit 10 (7 ∷ 2 ∷ 4 ∷ 3 ∷ [])
    on72 = cong (fst X.χ) A.r72
      ∙ X.reads 10 (7 ∷ 2 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 57 7 (SqRed⁺ 55 2 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
        (R.R.word-agrees 48 (7 ∷ 2 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

    on9 : fst row s₉ ≡ X.bit 10 (9 ∷ 4 ∷ 3 ∷ [])
    on9 = cong (fst X.χ) A.r9
      ∙ X.reads 10 (9 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 55 9 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
        (R.R.word-agrees 48 (9 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

    ong : fst row ∣ g ∣₂ ≡ X.bit 10 (4 ∷ 6 ∷ 3 ∷ 3 ∷ [])
    ong = cong (fst X.χ) A.rg
      ∙ X.reads 10 (4 ∷ 6 ∷ 3 ∷ 3 ∷ []) (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 51 3 (SqRed⁺ 48 3 u₄₈))))
        (R.R.word-agrees 48 (4 ∷ 6 ∷ 3 ∷ 3 ∷ []) u₄₈) tt

    ont : fst row ∣ t ∣₂ ≡ X.bit 10 (4 ∷ 6 ∷ 3 ∷ 3 ∷ [])
    ont = cong (fst X.χ) A.rt
      ∙ X.reads 10 (4 ∷ 6 ∷ 3 ∷ 3 ∷ []) (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 51 3 (SqRed⁺ 48 3 u₄₈))))
        (R.R.word-agrees 48 (4 ∷ 6 ∷ 3 ∷ 3 ∷ []) u₄₈) tt

module V64 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
    (ext : Window.Basis.Extend 50 13) (w : Word → Bool) where
  module A = On c e
  module X = Selector 50 13 ext w
  row : AbGroupHom (H target 64) Scalars
  row = compGroupHom (coHomHom∙ 64 A.J′.u) X.χ
  abstract
    on63 : fst row s₆₃ ≡ X.bit 10 (6 ∷ 3 ∷ 3 ∷ 1 ∷ [])
    on63 = cong (fst X.χ) A.v63
      ∙ X.reads 10 (6 ∷ 3 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 58 6 (SqRed⁺ 55 3 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
        (V.R.word-agrees 51 (6 ∷ 3 ∷ 3 ∷ 1 ∷ []) u₅₁) tt

    on72 : fst row s₇₂ ≡ X.bit 10 (7 ∷ 2 ∷ 3 ∷ 1 ∷ [])
    on72 = cong (fst X.χ) A.v72
      ∙ X.reads 10 (7 ∷ 2 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 57 7 (SqRed⁺ 55 2 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
        (V.R.word-agrees 51 (7 ∷ 2 ∷ 3 ∷ 1 ∷ []) u₅₁) tt

    on9 : fst row s₉ ≡ X.bit 10 (9 ∷ 3 ∷ 1 ∷ [])
    on9 = cong (fst X.χ) A.v9
      ∙ X.reads 10 (9 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 55 9 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁)))
        (V.R.word-agrees 51 (9 ∷ 3 ∷ 1 ∷ []) u₅₁) tt

    ong : fst row ∣ g ∣₂ ≡ X.bit 10 (2 ∷ 1 ∷ 7 ∷ 2 ∷ 1 ∷ []) B.+ X.bit 10 (8 ∷ 4 ∷ 1 ∷ [])
    ong = cong (fst X.χ) A.vg
      ∙ pres· (snd X.χ) (SqRed⁺ 62 2 (SqRed⁺ 61 1 (SqRed⁺ 54 7 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁))))) (SqRed⁺ 56 8 (SqRed⁺ 52 4 (SqRed⁺ 51 1 u₅₁)))
      ∙ cong₂ B._+_ (X.reads 10 (2 ∷ 1 ∷ 7 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 62 2 (SqRed⁺ 61 1 (SqRed⁺ 54 7 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁)))))
        (V.R.word-agrees 51 (2 ∷ 1 ∷ 7 ∷ 2 ∷ 1 ∷ []) u₅₁) tt) (X.reads 10 (8 ∷ 4 ∷ 1 ∷ []) (SqRed⁺ 56 8 (SqRed⁺ 52 4 (SqRed⁺ 51 1 u₅₁)))
        (V.R.word-agrees 51 (8 ∷ 4 ∷ 1 ∷ []) u₅₁) tt)

    ont : fst row ∣ t ∣₂ ≡ X.bit 10 (4 ∷ 6 ∷ 2 ∷ 1 ∷ []) B.+ X.bit 10 (4 ∷ 8 ∷ 1 ∷ [])
    ont = cong (fst X.χ) A.vt
      ∙ pres· (snd X.χ) (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁)))) (SqRed⁺ 60 4 (SqRed⁺ 52 8 (SqRed⁺ 51 1 u₅₁)))
      ∙ cong₂ B._+_ (X.reads 10 (4 ∷ 6 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁))))
        (V.R.word-agrees 51 (4 ∷ 6 ∷ 2 ∷ 1 ∷ []) u₅₁) tt) (X.reads 10 (4 ∷ 8 ∷ 1 ∷ []) (SqRed⁺ 60 4 (SqRed⁺ 52 8 (SqRed⁺ 51 1 u₅₁)))
        (V.R.word-agrees 51 (4 ∷ 8 ∷ 1 ∷ []) u₅₁) tt)

w5 : Word → Bool
w5 (9 ∷ 3 ∷ []) = true
w5 _ = false

w62 : Word → Bool
w62 (10 ∷ 5 ∷ []) = true
w62 _ = false

w8 : Word → Bool
w8 (9 ∷ 4 ∷ 2 ∷ []) = true
w8 _ = false

w63 : Word → Bool
w63 (13 ∷ 3 ∷ []) = true
w63 _ = false

w72 : Word → Bool
w72 (11 ∷ 5 ∷ []) = true
w72 _ = false

w9 : Word → Bool
w9 (9 ∷ 3 ∷ 1 ∷ []) = true
w9 _ = false

wg : Word → Bool
wg (8 ∷ 4 ∷ 1 ∷ []) = true
wg _ = false

wt : Word → Bool
wt (12 ∷ 1 ∷ []) = true
wt _ = false
