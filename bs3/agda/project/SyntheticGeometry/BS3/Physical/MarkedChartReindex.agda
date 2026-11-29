{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.MarkedChartReindex where

-- Descend a full marked comparison from sorted flags to the original
-- flags.  The resulting marks use the literal normalization and the
-- exact inverse-equivalence point path, as in ColoredChartCalibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath; compPathl-cancel)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
import SyntheticGeometry.BS3.Physical.MarkedMapsEquivalence as E
import SyntheticGeometry.BS3.Physical.MarkedTarget as Target

module Reindex {ℓI ℓW ℓX ℓY : Level}
  {I : Type ℓI} {W : Type ℓW} {X : Type ℓX} {Y : Type ℓY}
  (e : W ≃ X) (start : I → W) (source : I → X)
  (beta : (v : I) → e .fst (start v) ≡ source v)
  (raw literal : W → Y) (normalization : (w : W) → raw w ≡ literal w)
  (target : I → Y) (tail : (v : I) → literal (start v) ≡ target v) where

  back : (v : I) → invEq e (source v) ≡ start v
  back v = cong (invEq e) (sym (beta v)) ∙ retEq e (start v)
  sorted-mark : (v : I) → raw (start v) ≡ target v
  sorted-mark v = normalization (start v) ∙ tail v
  original-mark : (v : I) → raw (invEq e (source v)) ≡ target v
  original-mark v = normalization (invEq e (source v)) ∙ cong literal (back v) ∙ tail v
  sorted : M.Maps start target
  sorted = raw , sorted-mark
  original : M.Maps source target
  original = raw ∘ invEq e , original-mark

  abstract
    mark-readback : (v : I) → cong raw (back v) ∙ sorted-mark v ≡ original-mark v
    mark-readback v = assoc (cong raw (back v)) (normalization (start v)) (tail v)
      ∙ cong (_∙ tail v) (Square→compPath (λ i j → normalization (back v i) j))
      ∙ sym (assoc (normalization (invEq e (source v))) (cong literal (back v)) (tail v))

    comparison : M.Compare (M.pre (e .fst) beta original) sorted
    comparison = (λ w → cong raw (retEq e w)) , λ v →
      cong (_∙ sorted-mark v)
        (cong (cong raw) (sym (compPathl-cancel (cong (invEq e) (beta v)) (retEq e (start v)))))
      ∙ cong (_∙ sorted-mark v) (cong-∙ raw (cong (invEq e) (beta v)) (back v))
      ∙ sym (assoc (cong raw (cong (invEq e) (beta v))) (cong raw (back v)) (sorted-mark v))
      ∙ cong (cong raw (cong (invEq e) (beta v)) ∙_) (mark-readback v)

    descend : (old : M.Maps source target) (new : M.Maps start target)
      → M.Compare (M.pre (e .fst) beta old) new
      → M.Compare new sorted
      → M.Compare old original
    descend old new natural calibrated = E.reflect e beta
      (M.compose natural (M.compose calibrated (M.reverse comparison)))

  module Post {ℓZ : Level} {Z : Type ℓZ} (post : Y → Z)
    (destination : I → Z) (ends : (v : I) → post (target v) ≡ destination v) where
    final = Target.change post ends original
    moved = Target.change post ends sorted
    abstract
      compare : M.Compare (M.pre (e .fst) beta final) moved
      compare = M.compose (M.from-path (sym (Target.pre-natural (e .fst) beta post ends original)))
        (Target.compare post ends comparison)
      finish : (old : M.Maps source destination) (new : M.Maps start destination)
        → M.Compare (M.pre (e .fst) beta old) new
        → M.Compare new moved → M.Compare old final
      finish old new natural calibrated = E.reflect e beta
        (M.compose natural (M.compose calibrated (M.reverse compare)))
