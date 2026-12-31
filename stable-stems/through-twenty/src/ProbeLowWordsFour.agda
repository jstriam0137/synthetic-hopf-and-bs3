{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowWordsFour where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂; squash₂)
open IsGroupHom

-- The degree-four operations are spanned by Sq³ Sq¹ and Sq⁴.
-- The first one is detected as the kernel of Sq³.
open import ProbeLowWords
open import SteenrodCoefficient using (module Window)
open import BinarySubspace using (has; base; add; prop)
import BinaryJoinedLines
import SingleEMBasis
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel

module Four = BinaryJoinedLines.At.Plane (H (K 51) 55) (At.red-two (K 51) 55)
  (SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)) (SqRed⁺ 51 4 u51)
private
  module A = At (K 51)
  module P = Window 50 7 using (module G; module R)

abstract
  all₄ : (y : fst (H (K 51) 55)) → has Four.plane y
  all₄ = Window.all 50 4 (SingleEMBasis.Window.generate 50 4 (46 , refl))
    (has Four.plane) (prop Four.plane) (base Four.plane) (add Four.plane)
    (subst (has Four.plane) (sym (transportRefl (SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)))
       ∙ Window.on-point 50 4 (3 ∷ 1 ∷ []) refl) Four.first ,
     subst (has Four.plane) (sym (transportRefl (SqRed⁺ 51 4 u51))
       ∙ Window.on-point 50 4 (4 ∷ []) refl) Four.last , tt)

  closed₃ : SqRed⁺ 55 3 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)) ≡ 0ₕ∙ 58
  closed₃ = A.R.faithful 58 _ _ (A.R.word-agrees 51 (3 ∷ 3 ∷ 1 ∷ []) u51
      ∙ sym (P.G.+IdR _) ∙ P.R.cancels 5 ((3 ∷ 3 ∷ 1 ∷ []) ∷ []) refl
      ∙ sym (pres1 (snd (A.R.embed 58))))

  closed₂ : SqRed⁺ 56 2 (SqRed⁺ 55 1 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u51))) ≡ 0ₕ∙ 58
  closed₂ = A.R.faithful 58 _ _ (A.R.word-agrees 51 (2 ∷ 1 ∷ 3 ∷ 1 ∷ []) u51
      ∙ sym (P.G.+IdR _) ∙ P.R.cancels 5 ((2 ∷ 1 ∷ 3 ∷ 1 ∷ []) ∷ []) refl
      ∙ sym (pres1 (snd (A.R.embed 58))))

  closed₄ : (y : fst (H (K 51) 55)) → SqRed⁺ 55 3 y ≡ 0ₕ∙ 58 → has Four.B.line y
  closed₄ y = Four.remove (SqRed⁺Hom {A = K 51} 55 3) closed₃ live₂ y (all₄ y)

  same : {Y : Pointed₀} (x : fst (H Y 51)) → SqRed⁺ 53 2 (SqRed⁺ 51 2 x) ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 x)
  same {Y} x = U.R.faithful 55 _ _ (U.R.word-agrees 51 (2 ∷ 2 ∷ []) x
    ∙ sym (G.+IdR _) ∙ sym (R.sound 5 ((2 ∷ 2 ∷ []) ∷ []))
    ∙ R.sound 5 ((3 ∷ 1 ∷ []) ∷ []) ∙ G.+IdR _
    ∙ sym (U.R.word-agrees 51 (3 ∷ 1 ∷ []) x))
    where
    module U = At Y
    module G = AbGroupStr (snd U.V)
    module R = Cancel.At.With U.V U.M.action U.two (fst (U.R.embed 51) x)

  clear-v : (g : K 51 →∙ K 55) → ∣ g ∣₂ ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 u51) →
    (x : fst (H (K 55) 58)) → coHomFun∙ 58 g x ≡ 0ₕ∙ 58
  clear-v g e = Window.all 54 3 (SingleEMBasis.Window.generate 54 3 (51 , refl))
    (λ x → fst w x ≡ 0ₕ∙ 58) (λ _ → squash₂ _ _) (pres1 (snd w))
    (λ x y a b → pres· (snd w) x y ∙ cong₂ V._+_ a b ∙ V.+IdL _)
    (cong (fst w) (sym (Window.on-point 54 3 (2 ∷ 1 ∷ []) refl)
       ∙ transportRefl (SqRed⁺ 56 2 (SqRed⁺ 55 1 u55)))
       ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl)
       ∙ cong (λ z → SqRed⁺ 56 2 (SqRed⁺ 55 1 z)) e ∙ closed₂ ,
     cong (fst w) (sym (Window.on-point 54 3 (3 ∷ []) refl)
       ∙ transportRefl (SqRed⁺ 55 3 u55))
       ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl)
       ∙ cong (SqRed⁺ 55 3) e ∙ closed₃ , tt)
    where
    module V = AbGroupStr (snd (H (K 51) 58))
    w : AbGroupHom (H (K 55) 58) (H (K 51) 58)
    w = coHomHom∙ 58 g
