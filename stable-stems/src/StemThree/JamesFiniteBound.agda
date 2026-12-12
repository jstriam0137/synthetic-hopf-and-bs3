{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.JamesFiniteBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (image-precompose; isomorphism-bound)
open import StemThree.GroupImageBound using (kernel-read; extension-from-lift)
open import StemThree.CyclicCoordinateBound using (coordinate-bound)
open import StemThree.SmallSphereBounds using (five-two-bound; five-four-bound)
open import StemThree.RelativeThreeCoordinate using (relative-three)
import JamesRimPrimaryLift as J
import JamesRimFiniteStage as Fin
import RelativeBottomCollapse as B
import RelativeCoverDegree as Cal

module Read = J.J₂.LoopComparison 2 (sphereConnected 2)
  (isConnectedSubtr 2 1 (sphereConnected 2))

relative-read = π'∘∙Hom 4 J.realize
coordinate = compGroupHom (B.L.A→B 4) (GroupEquiv→GroupHom Cal.degree)

private
  bottom = B.B.A→B 4
  bottom-read = fst relative-read ∘ fst bottom

  coordinate-zero→bottom : (v : π' 5 J.Q.fib) →
    fst coordinate v ≡ pos 0 → isInIm bottom v
  coordinate-zero→bottom v null = B.zero→bottom v
    (sym (retEq (fst Cal.degree) (fst (B.L.A→B 4) v))
      ∙ cong (invEq (fst Cal.degree))
        (null ∙ sym (IsGroupHom.pres1 (snd (GroupEquiv→GroupHom Cal.degree))))
      ∙ retEq (fst Cal.degree) (1π' 5))

  zero-coordinate-bound : ImageBound 2 (kernel-read relative-read coordinate)
  zero-coordinate-bound = image-via (kernel-read relative-read coordinate) bottom-read
    (λ { (v , p) → PT.map (λ { (d , q) → d , cong (fst relative-read) q })
      (coordinate-zero→bottom v p) })
    (source-bound bottom-read five-two-bound)

-- The same coordinate-three correction works for every finite family.
-- In particular, no hypothesis that its entries are multiples of one
-- distinguished boundary class is used here.
relative-image-bound : ImageBound 6 (fst relative-read)
relative-image-bound = PT.rec (isPropImageBound 6 (fst relative-read))
  (λ { (k0 , null , degree) → coordinate-bound relative-read coordinate 2
    k0 degree (Fin.three-zero→real-zero k0 null) zero-coordinate-bound }) relative-three

stage-read = π'∘∙Hom 4 J.read-word
stage-quotient = J.Q.A→B 4
relative-inclusion = J.Q.fib→A 4

private
  triangle : (v : π' 5 J.Q.fib) →
    fst relative-read v ≡ fst stage-read (fst relative-inclusion v)
  triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (∘∙-assoc J.read-word (fst , refl) f)

  inclusion-image-bound : ImageBound 6 (fst stage-read ∘ fst relative-inclusion)
  inclusion-image-bound = image-via (fst stage-read ∘ fst relative-inclusion)
    (fst relative-read) (λ v → PT.∣ v , triangle v ∣₁) relative-image-bound

stage-image-bound : ImageBound 12 (fst stage-read)
stage-image-bound = extension-from-lift stage-read stage-quotient
  (fst relative-inclusion)
  (λ l f → five-four-bound l (fst stage-quotient ∘ f))
  (J.Q.Ker-A→B⊂Im-fib→A 4) inclusion-image-bound

loop-three-bound : Bound 12 (π' 5 (Ω (S₊∙ 3)))
loop-three-bound = image-surjection (fst stage-read)
  (post-surjective 4 J.read-word Read.cell→Ω-connected) stage-image-bound

six-three-bound : Bound 12 (π' 6 (S₊∙ 3))
six-three-bound = isomorphism-bound (ST.setTruncIso (botᵣIso {A = S₊∙ 2} 5))
  loop-three-bound
