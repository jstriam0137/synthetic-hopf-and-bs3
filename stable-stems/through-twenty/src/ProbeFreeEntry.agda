{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeEntry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; Sq⁺∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- Add a variable z in degree 53 to the projective loop family.
-- Only the fourth equation changes among the first five equations.
open import ProbeFreeDomain using (B; x; v; z; w; module I)
open import SteenrodChains using (shift; _#_)
open import StableProfiles using (P2; P3; R3)
import ProjectiveAxisReadings
import ProjectiveAxisSupport

private
  module A = At B
  module E = ProjectiveAxisSupport.On B x v w using (module C; entry)
  module V = AbGroupStr (snd (H B 55))
  abstract
    first : SqRed⁺ 51 1 ∣ x ∣₂ ≡ 0ₕ∙ 52
    first = sym (SqRed⁺-natural 51 1 ((λ e → fst (fst e)) , refl) ∣ I.s ∣₂)
      ∙ cong (coHomFun∙ 52 ((λ e → fst (fst e)) , refl)) (I.gap (Sq⁺∙ 51 1 ∘∙ I.s))
      ∙ pres1 (snd (coHomHom∙ {A = B} {B = I.Z} {G = ℤ/2} 52 ((λ e → fst (fst e)) , refl)))
  module R = ProjectiveAxisReadings.On B x v w first

entry : (i : ℕ) → B →∙ K (43 + shift P2 i)
entry 5 = z
entry i = E.entry i
module C = A.Classes P2 42 (λ i → ∣ entry i ∣₂)
row : (i : ℕ) → fst (H B (43 + shift P3 i))
row i = C.expression (shift P3 i) (R3 i)

abstract
  row₀ : row 0 ≡ 0ₕ∙ 46
  row₀ = R.row (0 , tt)
  row₁ : row 1 ≡ 0ₕ∙ 49
  row₁ = R.row (1 , tt)
  row₂ : row 2 ≡ 0ₕ∙ 53
  row₂ = R.row (2 , tt)
  row₃ : row 3 ≡ 0ₕ∙ 54
  row₃ = R.row (3 , tt)
  row₄ : row 4 ≡ SqRed⁺ 53 2 ∣ z ∣₂ V.+ R.h
  row₄ = cong₂ V._+_ a (sym (V.+IdL _) ∙ cong (V._+ tail₄) (sym b) ∙ R.row (4 , tt))
    where
    tail₄ : fst (H B 55)
    tail₄ = E.C.expression 12 (4 # (3 ∷ []) ∷ 3 # (4 ∷ []) ∷ 2 # (7 ∷ []) ∷ 1 # (8 ∷ []) ∷ [])
    a : C.term 12 (5 # (2 ∷ [])) ≡ SqRed⁺ 53 2 ∣ z ∣₂
    a = A.R.faithful 55 _ _ (C.actual 12 (5 # (2 ∷ [])) refl
      ∙ sym (A.R.word-agrees 53 (2 ∷ []) ∣ z ∣₂))
    b : E.C.term 12 (5 # (2 ∷ [])) ≡ V.0g
    b = A.R.faithful 55 _ _ (E.C.actual 12 (5 # (2 ∷ [])) refl
      ∙ sym (A.R.word-agrees 53 (2 ∷ []) ∣ E.entry 5 ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = B} 53 2))
