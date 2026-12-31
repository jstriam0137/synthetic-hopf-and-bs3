{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerVanishing where

-- The low relations imply the degree-60 relation on U⁺.
-- Transfer only the two input classes to the wider fibre, where
-- the first and second squares jointly detect degree 60.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)

private module ProbeRotationSquares where
  -- When Sq² x vanishes, the degree-60 variation is killed
  -- by Sq¹ and Sq². The identities hold on an arbitrary pointed type.
  open IsGroupHom

  open import ProbeRotationColumns using (expression)
  import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel

  module On (X : Pointed₀) where
    private
      module A = At X
      module G = AbGroupStr (snd A.V)
      module AtClass (d : ℕ) (u : fst (H X d)) where
        module R = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed d) u) using (cancels; value; read)
    abstract
      extra1 : (y : fst (H X 54)) → (SqRed⁺ 60 1 (SqRed⁺ 55 5 (SqRed⁺ 54 1 y))) ≡ 0ₕ∙ 61
      extra1 y = A.R.faithful 61 _ _ (A.R.word-agrees 54 (1 ∷ 5 ∷ 1 ∷ []) y
        ∙ sym (G.+IdR _) ∙ AtClass.R.cancels 54 y 6 ((1 ∷ 5 ∷ 1 ∷ []) ∷ []) refl
        ∙ sym (pres1 (snd (A.R.embed 61))))

      main1 : (x : fst (H X 53)) → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 →
        (SqRed⁺ 60 1 (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))) +ₕ∙ (SqRed⁺ 60 1 (SqRed⁺ 53 7 x)) ≡ 0ₕ∙ 61
      main1 x e = A.R.faithful 61 _ _ (pres· (snd (A.R.embed 61)) (SqRed⁺ 60 1 (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))) (SqRed⁺ 60 1 (SqRed⁺ 53 7 x))
        ∙ cong₂ G._+_ (A.R.word-agrees 53 (1 ∷ 4 ∷ 2 ∷ 1 ∷ []) x) (A.R.word-agrees 53 (1 ∷ 7 ∷ []) x)
        ∙ cong (AtClass.R.value 53 x (1 ∷ 4 ∷ 2 ∷ 1 ∷ []) G.+_) (sym (G.+IdR _)
          ∙ cong (AtClass.R.value 53 x (1 ∷ 7 ∷ []) G.+_) (sym tail))
        ∙ AtClass.R.cancels 53 x 7 ((1 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ (1 ∷ 7 ∷ []) ∷ (4 ∷ 2 ∷ 2 ∷ []) ∷ []) refl
        ∙ sym (pres1 (snd (A.R.embed 61))))
        where
        through : (f : AbGroupHom (H X 55) (H X 61)) → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 →
          fst (A.R.embed 61) (fst f (SqRed⁺ 53 2 x)) ≡ G.0g
        through f h = cong (fst (A.R.embed 61)) (cong (fst f) h ∙ pres1 (snd f))
          ∙ pres1 (snd (A.R.embed 61))
        tail : AtClass.R.read 53 x ((4 ∷ 2 ∷ 2 ∷ []) ∷ []) ≡ G.0g
        tail = cong₂ G._+_ (sym (A.R.word-agrees 53 (4 ∷ 2 ∷ 2 ∷ []) x) ∙ through (compGroupHom (SqRed⁺Hom 55 2) (compGroupHom (SqRed⁺Hom 57 4) idGroupHom)) e)
              (refl) ∙ G.+IdL _

      closed1 : (x : fst (H X 53)) (y : fst (H X 54)) → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 →
        SqRed⁺ 60 1 (expression {X} x y) ≡ 0ₕ∙ 61
      closed1 x y e = pres· (snd (SqRed⁺Hom {A = X} 60 1)) (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))
        ((SqRed⁺ 55 5 (SqRed⁺ 54 1 y)) +ₕ∙ (SqRed⁺ 53 7 x))
        ∙ cong ((SqRed⁺ 60 1 (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))) +ₕ∙_) (pres· (snd (SqRed⁺Hom {A = X} 60 1))
          (SqRed⁺ 55 5 (SqRed⁺ 54 1 y)) (SqRed⁺ 53 7 x)
          ∙ cong (_+ₕ∙ (SqRed⁺ 60 1 (SqRed⁺ 53 7 x))) (extra1 y) ∙ AbGroupStr.+IdL (snd (H X 61)) _)
        ∙ main1 x e

      extra2 : (y : fst (H X 54)) → (SqRed⁺ 60 2 (SqRed⁺ 55 5 (SqRed⁺ 54 1 y))) ≡ 0ₕ∙ 62
      extra2 y = A.R.faithful 62 _ _ (A.R.word-agrees 54 (2 ∷ 5 ∷ 1 ∷ []) y
        ∙ sym (G.+IdR _) ∙ AtClass.R.cancels 54 y 6 ((2 ∷ 5 ∷ 1 ∷ []) ∷ []) refl
        ∙ sym (pres1 (snd (A.R.embed 62))))

      main2 : (x : fst (H X 53)) → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 →
        (SqRed⁺ 60 2 (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))) +ₕ∙ (SqRed⁺ 60 2 (SqRed⁺ 53 7 x)) ≡ 0ₕ∙ 62
      main2 x e = A.R.faithful 62 _ _ (pres· (snd (A.R.embed 62)) (SqRed⁺ 60 2 (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))) (SqRed⁺ 60 2 (SqRed⁺ 53 7 x))
        ∙ cong₂ G._+_ (A.R.word-agrees 53 (2 ∷ 4 ∷ 2 ∷ 1 ∷ []) x) (A.R.word-agrees 53 (2 ∷ 7 ∷ []) x)
        ∙ cong (AtClass.R.value 53 x (2 ∷ 4 ∷ 2 ∷ 1 ∷ []) G.+_) (sym (G.+IdR _)
          ∙ cong (AtClass.R.value 53 x (2 ∷ 7 ∷ []) G.+_) (sym tail))
        ∙ AtClass.R.cancels 53 x 7 ((2 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ (2 ∷ 7 ∷ []) ∷ (4 ∷ 2 ∷ 1 ∷ 2 ∷ []) ∷ (5 ∷ 2 ∷ 2 ∷ []) ∷ (7 ∷ 2 ∷ []) ∷ []) refl
        ∙ sym (pres1 (snd (A.R.embed 62))))
        where
        through : (f : AbGroupHom (H X 55) (H X 62)) → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 →
          fst (A.R.embed 62) (fst f (SqRed⁺ 53 2 x)) ≡ G.0g
        through f h = cong (fst (A.R.embed 62)) (cong (fst f) h ∙ pres1 (snd f))
          ∙ pres1 (snd (A.R.embed 62))
        tail : AtClass.R.read 53 x ((4 ∷ 2 ∷ 1 ∷ 2 ∷ []) ∷ (5 ∷ 2 ∷ 2 ∷ []) ∷ (7 ∷ 2 ∷ []) ∷ []) ≡ G.0g
        tail = cong₂ G._+_ (sym (A.R.word-agrees 53 (4 ∷ 2 ∷ 1 ∷ 2 ∷ []) x) ∙ through (compGroupHom (SqRed⁺Hom 55 1) (compGroupHom (SqRed⁺Hom 56 2) (compGroupHom (SqRed⁺Hom 58 4) idGroupHom))) e)
              (cong₂ G._+_ (sym (A.R.word-agrees 53 (5 ∷ 2 ∷ 2 ∷ []) x) ∙ through (compGroupHom (SqRed⁺Hom 55 2) (compGroupHom (SqRed⁺Hom 57 5) idGroupHom)) e)
              (cong₂ G._+_ (sym (A.R.word-agrees 53 (7 ∷ 2 ∷ []) x) ∙ through (compGroupHom (SqRed⁺Hom 55 7) idGroupHom) e)
              (refl) ∙ G.+IdL _) ∙ G.+IdL _) ∙ G.+IdL _

      closed2 : (x : fst (H X 53)) (y : fst (H X 54)) → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 →
        SqRed⁺ 60 2 (expression {X} x y) ≡ 0ₕ∙ 62
      closed2 x y e = pres· (snd (SqRed⁺Hom {A = X} 60 2)) (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))
        ((SqRed⁺ 55 5 (SqRed⁺ 54 1 y)) +ₕ∙ (SqRed⁺ 53 7 x))
        ∙ cong ((SqRed⁺ 60 2 (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 x)))) +ₕ∙_) (pres· (snd (SqRed⁺Hom {A = X} 60 2))
          (SqRed⁺ 55 5 (SqRed⁺ 54 1 y)) (SqRed⁺ 53 7 x)
          ∙ cong (_+ₕ∙ (SqRed⁺ 60 2 (SqRed⁺ 53 7 x))) (extra2 y) ∙ AbGroupStr.+IdL (snd (H X 62)) _)
        ∙ main2 x e

import Cubical.HITs.SetTruncation as ST
open IsGroupHom

open import Cubical.Data.Sum.Base using (inl; inr)
open import ProbeRotationColumns using (expression; M; entry; value)
open import ChosenProbe using (c; reads)
open import PointwiseProbeNull using (module P)
open import TowerProbe using (G)
open import TowerProbeEquations using (module From)
open import Cubical.Foundations.GroupoidLaws using (lUnit)

import ProbeWideKernel
import ProbeWideDetection
import ProbeThirdSection
import ProbeLowTrackCover
import ProbeSecondTest
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

abstract
  natural : {A B : Pointed₀} (j : A →∙ B) (x : fst (H B 53)) (y : fst (H B 54)) →
    coHomFun∙ 60 j (expression {B} x y) ≡ expression {A} (coHomFun∙ 53 j x) (coHomFun∙ 54 j y)
  natural j = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ u v →
    cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)

open P using (U⁺; project)
private
  module A = ProbeWideKernel.On c reads using (U; to-G; low)
  module B = ProbeRotationSquares.On A.U using (closed1; closed2)
  module F (n : ℕ) = Exact.Functor ℤ/2 n
  j : U⁺ →∙ A.U
  fst j u = fst project u , snd (fst u)
  snd j i = pt G , lUnit (snd (From.equations c)) (~ i)
  abstract
    lift-kernel : (x : fst (H G 55)) → coHomFun∙ 55 project x ≡ 0ₕ∙ 55 → coHomFun∙ 55 A.to-G x ≡ 0ₕ∙ 55
    lift-kernel x h = T.rec (squash₂ (coHomFun∙ 55 A.to-G x) (0ₕ∙ 55)) (λ where
      (inl p) → cong (coHomFun∙ 55 A.to-G) p ∙ pres1 (snd (coHomHom∙ 55 A.to-G))
      (inr p) → cong (coHomFun∙ 55 A.to-G) p ∙ A.low) (ProbeThirdSection.line x h)

    pull : (n : ℕ) (x : fst (H G n)) →
      coHomFun∙ n j (coHomFun∙ n A.to-G x) ≡ coHomFun∙ n project x
    pull n x = F.compose n j A.to-G x ∙ F.homotopy n (A.to-G ∘∙ j) project (λ _ → refl) x

    clear : (x : fst (H G 53)) (y : fst (H G 54)) → SqRed⁺ 53 2 (coHomFun∙ 53 project x) ≡ 0ₕ∙ 55 →
      expression {U⁺} (coHomFun∙ 53 project x) (coHomFun∙ 54 project y) ≡ 0ₕ∙ 60
    clear x y e = sym (natural j a b ∙ cong₂ (expression {U⁺}) (pull 53 x) (pull 54 y))
      ∙ cong (coHomFun∙ 60 j) (ProbeWideDetection.On.trivial c reads (expression {A.U} a b)
        (B.closed1 a b p) (B.closed2 a b p)) ∙ pres1 (snd (coHomHom∙ 60 j))
      where
      a : fst (H A.U 53)
      a = coHomFun∙ 53 A.to-G x
      b : fst (H A.U 54)
      b = coHomFun∙ 54 A.to-G y
      p : SqRed⁺ 53 2 a ≡ 0ₕ∙ 55
      p = sym (SqRed⁺-natural 53 2 A.to-G x) ∙ lift-kernel (SqRed⁺ 53 2 x) (SqRed⁺-natural 53 2 project x ∙ e)

abstract
  vanish : (x : fst (H U⁺ 53)) (y : fst (H U⁺ 54)) → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 →
    expression {U⁺} x y ≡ 0ₕ∙ 60
  vanish x y e = T.rec2 (squash₂ (expression {U⁺} x y) (0ₕ∙ 60))
    (λ { (v , p) (w , q) → sym (cong₂ (expression {U⁺}) p q) ∙ clear v w (cong (SqRed⁺ 53 2) p ∙ e) })
    (ProbeSecondTest.cover₃ x) (ProbeLowTrackCover.On.onto54 c reads y)

  third : (m : U⁺ →∙ M) → coHomFun∙ 55 m (SqRed⁺ 53 2 ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55 →
    coHomFun∙ 60 m value ≡ 0ₕ∙ 60
  third m e = natural m ∣ entry 3 ∣₂ ∣ entry 4 ∣₂ ∙ vanish (coHomFun∙ 53 m ∣ entry 3 ∣₂)
    (coHomFun∙ 54 m ∣ entry 4 ∣₂) (sym (SqRed⁺-natural 53 2 m ∣ entry 3 ∣₂) ∙ e)
