{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripleSix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.SmallSphereBounds using (five-two-bound; five-four-bound)
open import StemThree.JamesExponent using (six-three-exponent)
import StemThree.JamesFiniteBound as Stage
import JamesRimPrimaryLift as J
import JamesRimFiniteStage as Fin
import RelativeBottomCollapse as B
import RelativeMeasuredCorrection as M
import ThirdJamesCorrection as James
import JamesQuadraticCollapse as Calibration

twelve : (x : π' 6 (S₊∙ 3)) → pos 12 ℤ[ π'Gr 5 (S₊∙ 3) ]· x ≡ 1π' 6
twelve = six-three-exponent

private
  L = π'Gr 4 (Ω (S₊∙ 3))
  module Ls = GroupStr (snd L)
  module R = GroupStr (snd M.G)
  module C = GroupStr (snd M.U)
  read = Stage.relative-read
  bottom-read = compGroupHom (B.B.A→B 4) read

  triple : GroupHom L L
  triple = multₗHom (Group→AbGroup L (π'-comm 3)) (pos 3)

  relative = compGroupHom read triple
  stage = compGroupHom Stage.stage-read triple

  -- The calibrated third-stage relation removes the entire coordinate
  -- of 3v. Reading the remaining bottom class gives the required triple.
  corrected : (v : fst M.G) → isInIm bottom-read (fst relative v)
  corrected v = PT.rec PT.squash₁ correct
    (James.calibrated-correction Calibration.collapse-calibration v)
    where
    t = pos 3 ℤ[ M.G ]· v
    correct : (Σ[ k ∈ fst M.G ] (fst M.erase k ≡ 1π' 5)
      × (fst M.axis k ≡ pos 3 ℤ[ M.U ]· fst M.axis v)) →
      isInIm bottom-read (fst relative v)
    correct (k , null , coordinate) = PT.map
      (λ { (b , over) → b , cong (fst read) over ∙ read-equal ∙ homPresℤ· read v (pos 3) })
      (B.zero→bottom delta axis-zero)
      where
      delta = t R.· R.inv k
      axis-zero : fst M.axis delta ≡ C.1g
      axis-zero = IsGroupHom.pres· (snd M.axis) t _
        ∙ cong₂ C._·_ (homPresℤ· M.axis v (pos 3) ∙ sym coordinate)
          (IsGroupHom.presinv (snd M.axis) k) ∙ C.·InvR _
      read-equal : fst read delta ≡ fst read t
      read-equal = IsGroupHom.pres· (snd read) t _
        ∙ cong (fst read t Ls.·_) (IsGroupHom.presinv (snd read) k
          ∙ cong Ls.inv (Fin.three-zero→real-zero k null) ∙ GroupTheory.inv1g L)
        ∙ Ls.·IdR _

  relative-bound : ImageBound 2 (fst relative)
  relative-bound = image-via (fst relative) (fst bottom-read) corrected
    (source-bound (fst bottom-read) five-two-bound)

  triangle : (v : fst M.G) → fst read v ≡ fst Stage.stage-read (fst Stage.relative-inclusion v)
  triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (∘∙-assoc J.read-word (fst , refl) f)

  inclusion-bound : ImageBound 2 (fst stage ∘ fst Stage.relative-inclusion)
  inclusion-bound = image-via (fst stage ∘ fst Stage.relative-inclusion)
    (fst relative) (λ v → PT.∣ v , cong (fst triple) (triangle v) ∣₁) relative-bound

  -- The quotient contributes at most two labels. Within each label
  -- differences lift to the relative term, with at most two more values.
  stage-bound : ImageBound 4 (fst stage)
  stage-bound = extension-from-lift stage Stage.stage-quotient
    (fst Stage.relative-inclusion)
    (λ l f → five-four-bound l (fst Stage.stage-quotient ∘ f))
    (J.Q.Ker-A→B⊂Im-fib→A 4) inclusion-bound

  loop-bound : ImageBound 4 (fst triple)
  loop-bound = precompose-surjection (fst triple) (fst Stage.stage-read)
    (post-surjective 4 J.read-word Stage.Read.cell→Ω-connected) stage-bound

  iso = ST.setTruncIso (botᵣIso {A = S₊∙ 2} 5)

three-bound : ImageBound 4 (λ x → pos 3 ℤ[ π'Gr 5 (S₊∙ 3) ]· x)
three-bound = image-via (pos 3 ℤ[ π'Gr 5 (S₊∙ 3) ]·_) (Iso.fun iso ∘ fst triple)
  (λ x → PT.∣ fst J.adjoint x , cong (Iso.fun iso) (sym (homPresℤ· J.adjoint x (pos 3)))
    ∙ Iso.sec iso _ ∣₁)
  (image-postcompose (fst triple) (Iso.fun iso) loop-bound)
