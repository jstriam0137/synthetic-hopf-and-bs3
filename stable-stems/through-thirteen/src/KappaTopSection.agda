{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaTopSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (pullback)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LayerWords using (module A)
open import OperationSpan using (K; u; tested; module Data; module Span)
open import KappaResolution
open IsGroupHom

-- Choose preimages of the thirteen basis words of degree 17.
-- This section is additive. Its values on the five coordinate
-- families will be identified by the Adem calculation.
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.CommRing using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import StemSeven.TenTools as Tools
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import Cubical.Data.Nat.Base using (_+_)
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
open import KappaPrimarySpan using (fund)
open E using (generator) renaming (sum to _⊕_; square to sq)
module B = Stable.At 17 17 (0 , refl)
choose : Word → E.Term 35
choose (10 ∷ 4 ∷ 2 ∷ 1 ∷ []) = (sq 10 (sq 4 (sq 2 (generator (0 , tt)))))
choose (10 ∷ 5 ∷ 2 ∷ []) = (sq 10 (sq 4 (generator (1 , tt))))
choose (11 ∷ 4 ∷ 2 ∷ []) = ((sq 9 (sq 4 (generator (2 , tt)))) ⊕ (sq 13 (sq 3 (generator (0 , tt)))))
choose (11 ∷ 5 ∷ 1 ∷ []) = (sq 11 (sq 5 (generator (0 , tt))))
choose (12 ∷ 4 ∷ 1 ∷ []) = (sq 12 (sq 4 (generator (0 , tt))))
choose (12 ∷ 5 ∷ []) = ((sq 12 (sq 2 (generator (1 , tt)))) ⊕ (sq 12 (sq 4 (generator (0 , tt)))))
choose (13 ∷ 3 ∷ 1 ∷ []) = (sq 13 (sq 3 (generator (0 , tt))))
choose (13 ∷ 4 ∷ []) = ((sq 10 (sq 3 (generator (2 , tt)))) ⊕ ((sq 12 (sq 2 (generator (1 , tt)))) ⊕ (sq 12 (sq 4 (generator (0 , tt))))))
choose (14 ∷ 2 ∷ 1 ∷ []) = (sq 14 (sq 2 (generator (0 , tt))))
choose (14 ∷ 3 ∷ []) = (sq 14 (generator (1 , tt)))
choose (15 ∷ 2 ∷ []) = ((sq 7 (sq 2 (generator (4 , tt)))) ⊕ (sq 13 (sq 3 (generator (0 , tt)))))
choose (16 ∷ 1 ∷ []) = (sq 16 (generator (0 , tt)))
choose (17 ∷ []) = ((sq 7 (sq 2 (generator (4 , tt)))) ⊕ ((sq 10 (sq 3 (generator (2 , tt)))) ⊕ ((sq 9 (sq 4 (generator (2 , tt)))) ⊕ ((sq 12 (sq 2 (generator (1 , tt)))) ⊕ ((sq 8 (sq 4 (sq 2 (generator (1 , tt))))) ⊕ ((sq 16 (generator (0 , tt))) ⊕ ((sq 14 (sq 2 (generator (0 , tt)))) ⊕ ((sq 13 (sq 3 (generator (0 , tt)))) ⊕ (sq 10 (sq 4 (sq 2 (generator (0 , tt)))))))))))))
choose _ = E.zero-term

module Section {Z : Pointed₀} (z : E.Generators (CohomologySquares Z)) where
  private
    G = coHomRedGr 35 ℤ/2 Z
    module V = AbGroupStr (snd G)
    scalar = CommRing→AbGroup BoolCR
    module S = AbGroupStr (scalar .snd)
    value : B.Word → fst G
    value i = E.evaluate (CohomologySquares Z) z (choose (fst i))
    assign : B.Word → Bool → fst G
    assign _ false = V.0g
    assign i true = value i
    adds : (i : B.Word) (a b : Bool) → assign i (a S.+ b) ≡ assign i a V.+ assign i b
    adds i false false = sym (V.+IdL _)
    adds i false true = sym (V.+IdL _)
    adds i true false = sym (V.+IdR _)
    adds i true true = sym (Tools.RedGroup.twice Z 35 (value i))
    extend : AbGroupHom B.Source G
    extend = UP.⊕HIT→H-hom B.Word (λ _ → Bool) (λ _ → scalar .snd) G
      (λ i → assign i , makeIsGroupHom (adds i))
    coords = GroupEquiv→GroupHom (invGroupEquiv B.reduced)

  abstract
    hom : AbGroupHom (coHomRedGr 35 ℤ/2 (K 18)) G
    hom = compGroupHom coords extend
    computes : (i : B.Word) → fst hom (B.word i) ≡ value i
    computes i = cong (fst extend) (cong (fst coords) (sym (B.reduced-word i))
      ∙ retEq (fst B.reduced) (B.S.B.B.basis i .fst true))

    on10-4-2-1 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (10 ∷ 4 ∷ 2 ∷ 1 ∷ []))
    on10-4-2-1 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (10 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((10 ∷ 4 ∷ 2 ∷ 1 ∷ []) , ((9 , refl) , (2 , refl) , ((3 , refl) , (0 , refl) , ((1 , refl) , (0 , refl) , ((0 , refl) , tt , tt)))) , refl)
    on10-5-2 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (10 ∷ 5 ∷ 2 ∷ []))
    on10-5-2 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (10 ∷ 5 ∷ 2 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((10 ∷ 5 ∷ 2 ∷ []) , ((9 , refl) , (0 , refl) , ((4 , refl) , (1 , refl) , ((1 , refl) , tt , tt))) , refl)
    on11-4-2 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (11 ∷ 4 ∷ 2 ∷ []))
    on11-4-2 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (11 ∷ 4 ∷ 2 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((11 ∷ 4 ∷ 2 ∷ []) , ((10 , refl) , (3 , refl) , ((3 , refl) , (0 , refl) , ((1 , refl) , tt , tt))) , refl)
    on11-5-1 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (11 ∷ 5 ∷ 1 ∷ []))
    on11-5-1 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (11 ∷ 5 ∷ 1 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((11 ∷ 5 ∷ 1 ∷ []) , ((10 , refl) , (1 , refl) , ((4 , refl) , (3 , refl) , ((0 , refl) , tt , tt))) , refl)
    on12-4-1 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (12 ∷ 4 ∷ 1 ∷ []))
    on12-4-1 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (12 ∷ 4 ∷ 1 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((12 ∷ 4 ∷ 1 ∷ []) , ((11 , refl) , (4 , refl) , ((3 , refl) , (2 , refl) , ((0 , refl) , tt , tt))) , refl)
    on12-5 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 12 (P.square 5 (P.generator (0 , tt)))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (12 ∷ 5 ∷ []))
    on12-5 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (12 ∷ 5 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((12 ∷ 5 ∷ []) , ((11 , refl) , (2 , refl) , ((4 , refl) , tt , tt)) , refl)
    on13-3-1 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (13 ∷ 3 ∷ 1 ∷ []))
    on13-3-1 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (13 ∷ 3 ∷ 1 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((13 ∷ 3 ∷ 1 ∷ []) , ((12 , refl) , (7 , refl) , ((2 , refl) , (1 , refl) , ((0 , refl) , tt , tt))) , refl)
    on13-4 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 13 (P.square 4 (P.generator (0 , tt)))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (13 ∷ 4 ∷ []))
    on13-4 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (13 ∷ 4 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((13 ∷ 4 ∷ []) , ((12 , refl) , (5 , refl) , ((3 , refl) , tt , tt)) , refl)
    on14-2-1 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (14 ∷ 2 ∷ 1 ∷ []))
    on14-2-1 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (14 ∷ 2 ∷ 1 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((14 ∷ 2 ∷ 1 ∷ []) , ((13 , refl) , (10 , refl) , ((1 , refl) , (0 , refl) , ((0 , refl) , tt , tt))) , refl)
    on14-3 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 14 (P.square 3 (P.generator (0 , tt)))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (14 ∷ 3 ∷ []))
    on14-3 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (14 ∷ 3 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((14 ∷ 3 ∷ []) , ((13 , refl) , (8 , refl) , ((2 , refl) , tt , tt)) , refl)
    on15-2 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 15 (P.square 2 (P.generator (0 , tt)))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (15 ∷ 2 ∷ []))
    on15-2 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (15 ∷ 2 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((15 ∷ 2 ∷ []) , ((14 , refl) , (11 , refl) , ((1 , refl) , tt , tt)) , refl)
    on16-1 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 16 (P.square 1 (P.generator (0 , tt)))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (16 ∷ 1 ∷ []))
    on16-1 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (16 ∷ 1 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((16 ∷ 1 ∷ []) , ((15 , refl) , (14 , refl) , ((0 , refl) , tt , tt)) , refl)
    on17 : fst hom (P.evaluate (CohomologySquares (K 18)) fund (P.square 17 (P.generator (0 , tt))))
      ≡ E.evaluate (CohomologySquares Z) z (choose (17 ∷ []))
    on17 = cong (fst hom) (sym (Tools.RedGroup.strip (K 18) 35 (Red.output-degree 18 (17 ∷ []) ∙ cong (18 +_) refl) _)) ∙ computes ((17 ∷ []) , ((16 , refl) , tt , tt) , refl)
