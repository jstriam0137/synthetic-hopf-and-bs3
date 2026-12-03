{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCoefficientOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (congSuspEquiv; toΩ→fromSusp)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (pair; into; boundary)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (Disk)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops; universal; track; on-sphere)
import HopfInvariantOne.Geometry.ColoredJoinCochainIncidence as I
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as Target
import HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces as Faces
import HopfInvariantOne.Geometry.ColoredJoinRadialSphere as Sphere
import HopfInvariantOne.Geometry.ColoredJoinRadialEquivalence as Rad
import HopfInvariantOne.Geometry.CofiberCounit as C

private
  f : (s : ℕ) → boundary (pair s) → Disk s
  f s = into (pair s)
  ends : (s : ℕ) → Faces.Pair.enter (f s) ≡ f (suc s)
  ends s = funExt λ where
    (inl d) → refl
    (inr (inl b)) → refl
    (inr (inr tt)) → refl
    (inr (push b j)) → refl
    (push b j) → refl
  module Shift (s : ℕ) where
    module S = Sphere.At (f s)
    line : (i : I) → Susp∙ (typ S.Q) ≃∙ cofib∙ (ends s i)
    line i = transport-filler (λ j → Susp∙ (typ S.Q) ≃∙ cofib∙ (ends s j)) S.orientation i
    module With (Z : Pointed₀) (h : typ (Loops (suc s) Z)) where
      v : C.ConeData (f s) (Ω Z)
      v = universal s (Ω Z) h , track s (Ω Z) h
      module K = S.Compute Z v
      compare : PathP (λ i → cofib∙ (ends s i) →∙ Z)
        (C.cone-to-map S.F.enter Z (Rad.At.radial (f s) Z v)) (on-sphere (suc s) Z h)
      compare i .fst (inl tt) = pt Z
      compare i .fst (inr (inl d)) = pt Z
      compare i .fst (inr (inr tt)) = pt Z
      compare i .fst (inr (push d t)) = universal s (Ω Z) h d t
      compare i .fst (push (inl d) t) = pt Z
      compare i .fst (push (inr (inl b)) t) = pt Z
      compare i .fst (push (inr (inr tt)) t) = pt Z
      compare i .fst (push (inr (push b j)) t) = track s (Ω Z) h b t j
      compare i .fst (push (push b j) t) = pt Z
      compare i .snd = refl
      computes : on-sphere (suc s) Z h ∘∙ ≃∙map (line i1) ≡ toΩ→fromSusp (on-sphere s (Ω Z) h)
      computes = sym (λ i → compare i ∘∙ ≃∙map (line i)) ∙ K.suspended

  endpoints : Iso (Target.Target zero (F.suc F.zero)) (typ (cofib∙ (f 0)))
  Iso.fun endpoints north = inl tt
  Iso.fun endpoints south = inr tt
  Iso.fun endpoints (merid () k)
  Iso.inv endpoints (inl tt) = north
  Iso.inv endpoints (inr tt) = south
  Iso.inv endpoints (push () k)
  Iso.sec endpoints (inl tt) = refl
  Iso.sec endpoints (inr tt) = refl
  Iso.sec endpoints (push () k)
  Iso.ret endpoints north = refl
  Iso.ret endpoints south = refl
  Iso.ret endpoints (merid () k)

core : (s : ℕ) (i : F.Fin (suc (suc s))) → Target.Target s i ≃ typ (cofib∙ (f s))
core s F.zero = idEquiv _
core zero (F.suc F.zero) = isoToEquiv endpoints
core (suc s) (F.suc i) = compEquiv (congSuspEquiv (core s i)) (Shift.line s i1 .fst)

represents : (s : ℕ) (i : F.Fin (suc (suc s))) (Z : Pointed₀) (h : typ (Loops s Z)) (x : Target.Target s i) →
  I.evaluate s i Z h x ≡ on-sphere s Z h .fst (core s i .fst x)
represents s F.zero Z h x = refl
represents zero (F.suc F.zero) Z h north = refl
represents zero (F.suc F.zero) Z h south = refl
represents zero (F.suc F.zero) Z h (merid () k)
represents (suc s) (F.suc i) Z h x = first x ∙ sym (cong (λ m → m .fst (congSuspEquiv (core s i) .fst x)) (Shift.With.computes s Z h))
  where
  first : (x : Target.Target (suc s) (F.suc i)) →
    I.evaluate (suc s) (F.suc i) Z h x ≡ toΩ→fromSusp (on-sphere s (Ω Z) h) .fst (congSuspEquiv (core s i) .fst x)
  first north = refl
  first south = refl
  first (merid a k) j = represents s i (Ω Z) h a j k

-- Every positive-dimensional facet equivalence is pointed at the same
-- side apex. In the successor case the south pole reaches the north
-- pole along the meridian of the quotient basepoint.
facet-pointed : (s : ℕ) (i : F.Fin (suc (suc (suc s)))) →
  (Target.One.B (suc s) , inr (inr tt)) ≃∙ cofib∙ (f (suc s))
facet-pointed s i .fst = compEquiv (Target.orientation (suc s) i) (core (suc s) i)
facet-pointed s F.zero .snd = refl
facet-pointed s (F.suc i) .snd = cong (Shift.line s i1 .fst .fst) (sym (merid (pt (cofib∙ (f s))))) ∙ Shift.line s i1 .snd
