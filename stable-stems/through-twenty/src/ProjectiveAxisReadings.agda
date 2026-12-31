{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProjectiveAxisReadings where

-- Five columns suffice. The sixth row cancels by Sq¹ Sq⁶ = Sq⁷.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import AdamsTerms using (H)
open import SteenrodChains using (_#_; shift; good; all)
open import SteenrodBasisCoverage using (True)
open import StableProfiles using (P2; P3; R3)
open import SuspendedProjectiveClass using (K)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import ProjectiveAxisClasses
import ProjectiveAxisSupport as Support
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
open IsGroupHom

module On (U : Pointed₀) (x v : U →∙ K 51) (w : U →∙ K 61)
  (first : SqRed⁺ 51 1 ∣ x ∣₂ ≡ 0ₕ∙ 52) where
  module A₂ = Support.On U x v w using (module A; module C; module G; cut; entry)
  open A₂ public using (entry; module A; module G; module C)
  open C.Full using (read; term)
  open ProjectiveAxisClasses.Maps U x v w public using (h; a; seventh; eighth; y; z) renaming (augmented to m)

  expected : (i : ℕ) → fst (H U (43 + shift P3 i))
  expected 4 = h
  expected 5 = m
  expected 7 = seventh
  expected 8 = eighth
  expected _ = 0ₕ∙ _

  private
    module R = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 51) ∣ x ∣₂)
    module S = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 51) ∣ v ∣₂) using (cancels)
    E : (d : ℕ) → fst (H U d) → fst A.V
    E d = fst (A.R.embed d)

    abstract
      vanish : (k : ℕ) → term (3 # (k ∷ 1 ∷ [])) ≡ G.0g
      vanish k = cong (fst (A.T.Sq k)) (sym (A.R.word-agrees 51 (1 ∷ []) ∣ x ∣₂)
        ∙ cong (E 52) first ∙ pres1 (snd (A.R.embed 52))) ∙ pres1 (snd (A.T.Sq k))

      via : (i : ℕ) → term (7 # (i ∷ [])) ≡ R.value (i ∷ 6 ∷ 3 ∷ [])
      via i = cong (fst (A.T.Sq i)) (A.R.word-agrees 51 (6 ∷ 3 ∷ []) ∣ x ∣₂)

      sixth : term (7 # (1 ∷ [])) G.+ (term (3 # (7 ∷ 3 ∷ [])) G.+ G.0g) ≡ G.0g
      sixth = cong (G._+ (term (3 # (7 ∷ 3 ∷ [])) G.+ G.0g)) (via 1)
        ∙ R.cancels 5 ((1 ∷ 6 ∷ 3 ∷ []) ∷ (7 ∷ 3 ∷ []) ∷ []) refl

      third : term (7 # (3 ∷ [])) ≡ G.0g
      third = via 3 ∙ sym (G.+IdR _) ∙ R.cancels 5 ((3 ∷ 6 ∷ 3 ∷ []) ∷ []) refl

    zero : (k : ℕ) → G.0g ≡ E k (0ₕ∙ k)
    zero k = sym (pres1 (snd (A.R.embed k)))

    plus : (d : ℕ) (u v : fst (H U d)) {s t : fst A.V} →
      s ≡ E d u → t ≡ E d v → s G.+ t ≡ E d (AbGroupStr._+_ (snd (H U d)) u v)
    plus d u v e f = cong₂ G._+_ e f ∙ sym (pres· (snd (A.R.embed d)) u v)

    skip : {s t r : fst A.V} → s ≡ G.0g → t ≡ r → s G.+ t ≡ r
    skip e f = cong₂ G._+_ e f ∙ G.+IdL _

    end : {s t : fst A.V} → s ≡ t → s G.+ G.0g ≡ t
    end p = G.+IdR _ ∙ p

    check : (i : ℕ) → True (all (good P2 (shift P3 i)) (R3 i)) →
      read (Support.trim (R3 i)) ≡ E (43 + shift P3 i) (expected i) →
      C.expression (shift P3 i) (R3 i) ≡ expected i
    check i g e = A.R.faithful (43 + shift P3 i) _ _
      (C.homogeneous (shift P3 i) (R3 i) g ∙ A₂.cut (R3 i) ∙ e)

  abstract
    row : (i : Fin 9) → C.expression (shift P3 (fst i)) (R3 (fst i)) ≡ expected (fst i)
    row (0 , tt) = check 0 tt (zero 46)
    row (1 , tt) = check 1 tt (zero 49)
    row (2 , tt) = check 2 tt (cong (G._+ G.0g) (cong (fst (A.T.Sq 1))
      (A.R.word-agrees 51 (1 ∷ []) ∣ v ∣₂)) ∙ S.cancels 5 ((1 ∷ 1 ∷ []) ∷ []) refl ∙ zero 53)
    row (3 , tt) = check 3 tt (end (vanish 2 ∙ zero 54))
    row (4 , tt) = check 4 tt (plus 55 (SqRed⁺ 52 3 y) (SqRed⁺ 51 4 ∣ x ∣₂)
      (sym (A.R.word-agrees 52 (3 ∷ []) y))
      (end (sym (A.R.word-agrees 51 (4 ∷ []) ∣ x ∣₂))))
    row (5 , tt) = check 5 tt (plus 60 (SqRed⁺ 59 1 (SqRed⁺ 51 8 ∣ v ∣₂)) _
      (sym (A.R.word-agrees 59 (1 ∷ []) (SqRed⁺ 51 8 ∣ v ∣₂)))
      (plus 60 (SqRed⁺ 54 6 (SqRed⁺ 52 2 y)) _
        (sym (A.R.word-agrees 52 (6 ∷ 2 ∷ []) y))
        (plus 60 z (SqRed⁺ 52 8 y)
          (sym (A.R.word-agrees 51 (6 ∷ 3 ∷ []) ∣ x ∣₂))
          (cong₂ G._+_ refl (end (vanish 8)) ∙ G.+IdR _ ∙ sym (A.R.word-agrees 52 (8 ∷ []) y)))))
    row (6 , tt) = check 6 tt (sixth ∙ zero 61)
    row (7 , tt) = check 7 tt
      (plus 63 (SqRed⁺ 61 2 ∣ w ∣₂) (SqRed⁺ 55 8 (SqRed⁺ 51 4 ∣ x ∣₂))
        (sym (A.R.word-agrees 61 (2 ∷ []) ∣ w ∣₂))
        (skip third (end (sym (A.R.word-agrees 51 (8 ∷ 4 ∷ []) ∣ x ∣₂)))))
    row (8 , tt) = check 8 tt
      (plus 64 (SqRed⁺ 62 2 (SqRed⁺ 61 1 ∣ w ∣₂)) _
        (sym (A.R.word-agrees 61 (2 ∷ 1 ∷ []) ∣ w ∣₂))
        (plus 64 (SqRed⁺ 60 4 z) (SqRed⁺ 56 8 (SqRed⁺ 52 4 y))
          (sym (A.R.word-agrees 60 (4 ∷ []) z))
          (cong₂ G._+_ refl (end (vanish 12)) ∙ G.+IdR _ ∙ sym (A.R.word-agrees 52 (8 ∷ 4 ∷ []) y))))
