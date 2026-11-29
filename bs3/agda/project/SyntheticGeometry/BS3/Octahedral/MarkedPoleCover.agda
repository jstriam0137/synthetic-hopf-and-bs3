{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.MarkedPoleCover where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fibration
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.Assembly
open import SyntheticGeometry.BS3.Polar.SignDetection using (polar-forget-signs)
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as R
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Antipode
import SyntheticGeometry.BS3.Octahedral.Frames as F
open import SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops using (Oriented)

module Axis (ax : (T : R.Base) (i : R.Axes T)
  → PolarChart (R.FlagFamily T) (Antipode.reflection T .fst)) where
  marked : F.Marks.Axial → polar-frame-total
  marked ((T , w) , i) = ax T i .fst , chart-on-frames (ax T i) .fst w

  labels : F.Marks.Axial → TwoPointSets
  labels = polar-forget-signs ∘ marked

  forget : Oriented → F.Marks.Axial
  forget (w , v) = w , R.forget-sign (w .fst) v

  module Ends (ends : (T : R.Base) (i : R.Axes T) → R.Signs T i ≃ (ax T i .fst .fst .fst)) where
    orient : (x : Oriented) → labels (forget x) .fst
    orient (w , v) = ends (w .fst) (R.forget-sign (w .fst) v) .fst (v , refl)

    private
      reorder : Iso (Σ[ x ∈ F.Marks.Axial ] R.Signs (x .fst .fst) (x .snd))
        (Σ[ w ∈ F.Frames ] Σ (R.Axes (w .fst)) (R.Signs (w .fst)))
      reorder .Iso.fun ((w , i) , s) = w , i , s
      reorder .Iso.inv (w , i , s) = (w , i) , s
      reorder .Iso.sec _ = refl
      reorder .Iso.ret _ = refl

    all-orientations : (Σ[ x ∈ F.Marks.Axial ] labels x .fst) ≃ Oriented
    all-orientations = compEquiv (Σ-cong-equiv-snd (λ x → invEquiv (ends (x .fst .fst) (x .snd))))
      (compEquiv (isoToEquiv reorder)
        (Σ-cong-equiv-snd (λ w → invEquiv (Fibration.totalEquiv (R.forget-sign (w .fst))))))
