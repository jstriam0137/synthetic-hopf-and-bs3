{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarComparisonComputation where

-- The canonical actual free-resolution comparison into the normalized
-- bar has an explicit coordinate formula. An ordered atomic cocycle
-- evaluates by decrementing precisely its successive generator indices.
-- No assumed shuffle map or unspecified comparison is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (injSuc; snotz)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Empty as Empty using ()
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.FreeResolutionComparison as RC
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorGradedDifferential as Graded
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.ExteriorFiniteResolution as Finite
import HopfInvariantOne.Algebra.ExteriorStepSelection as Steps
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as Primitive
import HopfInvariantOne.Algebra.ExteriorBarHomotopyPairing as Pairing

private
  zero-augmentation : (n : ℕ) (a : E.Index n) → E.degree n a ≡ zero
    → Augmentation.coefficient n a .fst (CommRingStr.1r (E.Ring n .snd)) ≡ true
  zero-augmentation zero tt p = refl
  zero-augmentation (suc n) (zero , a) p = zero-augmentation n a p
  zero-augmentation (suc n) (suc k , a) p = Empty.rec (snotz p)

module Construction (n : ℕ) where
  module P = Pairing.Construction n
  module W = P.W
  module N = P.N
  module Source = Finite.Construction n
  private
    R = W.Res.R
    K = W.Res.K
    module G = Graded.Construction n
    module SG (q : ℕ) = FM.Construction R (Source.Index q)
    module Impl = RC.Construction R K Source.Index Source.complex W.Res.augmented-complex W.Res.splitting
    module RS = CommRingStr (E.Ring n .snd)
    module BS = CommRingStr (BoolCR .snd)

  comparison : RC.ChainMap Source.augmented-complex W.Res.augmented-complex
  comparison = Impl.chainMap

  map : (q : ℕ) → LeftModuleHom (SG.Free q) (N.At.Free q)
  map = RC.ChainMap.map comparison

  first-generator : (a : Source.Index zero)
    → map zero .fst (SG.generator zero a) ≡ N.At.generator zero tt
  first-generator a = FM.Construction.scalar-unit R (N.Word zero)
      (W.Res.initial .fst (RC.FreeComplex.augmentation Source.complex .fst (SG.generator zero a)))
    ∙ cong (W.Res.initial .fst)
      (Augmentation.augmentation-basis n (a .fst) RS.1r ∙ zero-augmentation n (a .fst) (a .snd))
    ∙ cong (N.At.inclusion zero tt .fst) (IsCommRingHom.pres1 (Augmentation.ring-unit n .snd))

  next-generator : (q : ℕ) (a : Source.Index (suc q))
    → map (suc q) .fst (SG.generator (suc q) a)
      ≡ P.H.homotopy q .fst (map q .fst (G.differential q .fst (SG.generator (suc q) a)))
  next-generator q a = FM.Construction.scalar-unit R (N.Word (suc q))
    (P.H.homotopy q .fst (map q .fst (G.differential q .fst (SG.generator (suc q) a))))

  coordinate : (q : ℕ) → W.Word q → Source.Index q → Bool
  coordinate q w a = W.cochain q w .fst (map q .fst (SG.generator q a))

  gradedEvaluate : (q : ℕ) (a : Source.Index (suc q))
    → (Source.Index q → Bool) → Maybe (D.Step n (a .fst)) → Bool
  gradedEvaluate q a f nothing = false
  gradedEvaluate q a f (just s) = f (s .D.Step.destination , injSuc (s .D.Step.lowers ∙ a .snd))

  expected : (q : ℕ) → W.Word q → Source.Index q → Bool
  expected zero tt a = true
  expected (suc q) (i , w) a = gradedEvaluate q a (expected q w) (Steps.decrement n i (a .fst))

  private
    toTarget : (q : ℕ) → LeftModuleHom (D.At.Free n) (N.At.Free q)
    toTarget q = compLeftModuleHom (G.At.extract-linear q) (map q)

    totalCoordinate : (q : ℕ) → W.Word q → E.Index n → Bool
    totalCoordinate q w a = W.cochain q w .fst (toTarget q .fst (D.At.generator n a))

    functional : (q : ℕ) (i : Fin.Fin n) (w : W.Word q) → AbGroupHom (D.At.Group n) AC.Scalars
    functional q i w = compGroupHom
      (compGroupHom (FM.Maps.underlying R {M = D.At.Free n} {N = N.At.Free q} (toTarget q)) (P.H.homotopy q))
      (P.additive (suc q) (i , w))

    functional-coefficient : (q : ℕ) (i : Fin.Fin n) (w : W.Word q)
      (a : E.Index n) (r : R .fst) → Primitive.augmentation n .fst r ≡ false
        → functional q i w .fst (D.At.inclusion n a .fst r)
          ≡ BS._·_ (Primitive.linear n i .fst r) (totalCoordinate q w a)
    functional-coefficient q i w a r augmented = cong
      (λ x → W.cochain (suc q) (i , w) .fst (P.H.homotopy q .fst x))
      (cong (toTarget q .fst) (sym (D.At.scalar-generator n a r))
        ∙ IsLeftModuleHom.pres⋆ (toTarget q .snd) r (D.At.generator n a))
      ∙ P.ideal-homotopy q i w r augmented (toTarget q .fst (D.At.generator n a))

    sum-coordinate : (q : ℕ) (i : Fin.Fin n) (w : W.Word q) {a : E.Index n}
      (ss : List (D.Step n a)) → Steps.All Steps.Augmented ss
      → functional q i w .fst (D.sumSteps n ss) ≡ Steps.stepSum n i (totalCoordinate q w) ss
    sum-coordinate q i w [] Steps.nil = IsGroupHom.pres1 (functional q i w .snd)
    sum-coordinate q i w (s ∷ ss) (Steps.cons augmented rest) = IsGroupHom.pres· (functional q i w .snd)
      (D.At.inclusion n (s .D.Step.destination) .fst (s .D.Step.coefficient)) (D.sumSteps n ss)
      ∙ cong₂ BS._+_ (functional-coefficient q i w (s .D.Step.destination) (s .D.Step.coefficient) augmented)
        (sum-coordinate q i w ss rest)

    source-expansion : (q : ℕ) (a : Source.Index (suc q))
      → G.differential q .fst (SG.generator (suc q) a)
        ≡ G.At.extract q .fst (D.sumSteps n (D.steps n (a .fst)))
    source-expansion q a = sym (cong (G.differential q .fst) (G.At.selected (suc q) (a .fst) (a .snd) RS.1r))
      ∙ sym (G.extract-differential q (D.At.generator n (a .fst)))
      ∙ cong (G.At.extract q .fst) (D.on-generator n (a .fst))

    evaluate-grade : (q : ℕ) (a : Source.Index (suc q)) (w : W.Word q) (m : Maybe (D.Step n (a .fst)))
      → Steps.evaluate (totalCoordinate q w) m ≡ gradedEvaluate q a (coordinate q w) m
    evaluate-grade q a w nothing = refl
    evaluate-grade q a w (just s) = cong (λ x → W.cochain q w .fst (map q .fst x))
      (G.At.selected q (s .D.Step.destination) (injSuc (s .D.Step.lowers ∙ a .snd)) RS.1r)

  coordinate-next : (q : ℕ) (i : Fin.Fin n) (w : W.Word q) (a : Source.Index (suc q))
    → coordinate (suc q) (i , w) a
      ≡ gradedEvaluate q a (coordinate q w) (Steps.decrement n i (a .fst))
  coordinate-next q i w a = cong (W.cochain (suc q) (i , w) .fst) (next-generator q a)
    ∙ cong (λ x → W.cochain (suc q) (i , w) .fst (P.H.homotopy q .fst (map q .fst x))) (source-expansion q a)
    ∙ sum-coordinate q i w (D.steps n (a .fst)) (Steps.steps-augmented n (a .fst))
    ∙ Steps.step-selection n i (a .fst) (totalCoordinate q w)
    ∙ evaluate-grade q a w (Steps.decrement n i (a .fst))

  private
    evaluate-cong : (q : ℕ) (a : Source.Index (suc q)) (f g : Source.Index q → Bool)
      → ((b : Source.Index q) → f b ≡ g b) → (m : Maybe (D.Step n (a .fst)))
      → gradedEvaluate q a f m ≡ gradedEvaluate q a g m
    evaluate-cong q a f g same nothing = refl
    evaluate-cong q a f g same (just s) = same _

  comparison-computation : (q : ℕ) (w : W.Word q) (a : Source.Index q)
    → coordinate q w a ≡ expected q w a
  comparison-computation zero tt a = cong (W.cochain zero tt .fst) (first-generator a) ∙ W.cochain-generator zero tt tt
  comparison-computation (suc q) (i , w) a = coordinate-next q i w a
    ∙ evaluate-cong q a (coordinate q w) (expected q w) (comparison-computation q w) (Steps.decrement n i (a .fst))
