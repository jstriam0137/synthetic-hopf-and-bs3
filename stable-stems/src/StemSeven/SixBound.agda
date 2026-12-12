{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixBound where

-- A relative form of the size estimate. The bottom term measures only
-- the image of the sixfold suspension in the target of the readout.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift; extension; kernel-read)
open import StemSeven.Projection using (G; D₇; Projection; SphereFibre)
open import StemSeven.SixKernel using (E; first)
import StemSeven.JamesDescent as J
import StemSeven.JamesBound as B
import StemSeven.JamesResidual as R
import StemSeven.Parity as P

module C = R.Cokernel E (π'-comm 14 {A = S₊∙ 9})

private
  onto : isSurjective C.project
  onto = SQ.[]surjective

  one : ImageBound 1 (fst C.project ∘ fst E)
  one l f = T.∣ (λ _ → fzero) , (λ i j _ →
    C.kills _ T.∣ f i , refl ∣₁ ∙ sym (C.kills _ T.∣ f j , refl ∣₁)) ∣₁

  parity : ImageBound 2 (fst P.χ)
  parity l f = T.∣ fst P.χ ∘ f , (λ _ _ p → p) ∣₁

module On (susp : isSurjective first) (h : Projection) (s : SphereFibre h) where
  private
    module V = P.On h s

  module With {d : ℕ} (res : ImageBound d (fst R.residual)) where
    abstract
      readout : {m : ℕ} {H : Group₀} (f : GroupHom G H)
        → ImageBound m (fst f ∘ fst E)
        → ImageBound (2 · (2 · (2 · (d · m)))) (fst f)
      readout {m} {H} f below =
        extension-from-lift f P.χ (fst P.double) parity (λ g → ker∈im (V.exact g))
          (J.ToSeven.image high (J.ToSix.image (compGroupHom B.Six.suspension high) mid))
        where
        high : GroupHom D₇ H
        high = compGroupHom P.double f

        low : ImageBound m (fst high ∘ fst R.triple)
        low = precompose-surjection (fst high ∘ fst R.triple) (fst first) susp below

        mid : ImageBound (d · m) (fst high ∘ fst J.double)
        mid = extension (compGroupHom J.double high) R.residual res
          (image-via (kernel-read (compGroupHom J.double high) R.residual)
            (fst high ∘ fst R.triple)
            (λ { (x , p) → T.map (λ { (u , r) → u , cong (fst high) r })
              (R.C.kernel (fst J.double x) p) }) low)

      quotient : Bound (2 · (2 · (2 · (d · 1)))) (fst C.Q)
      quotient = image-surjection (fst C.project) onto (readout C.project one)

      total : {m : ℕ} → ImageBound m (fst E) → Bound (2 · (2 · (2 · (d · m)))) (fst G)
      total = readout idGroupHom
