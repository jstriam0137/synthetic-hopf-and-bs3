{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedReduction where

-- If reduction admits a section in degree n and H^(n-1) vanishes,
-- lift every actual map together with a chosen component of its
-- comparison path. The section needs to act only on cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import PointwiseAdem using (E)
open import EMTrackTest using (module At)
open import AdamsTerms using (H)
open IsGroupHom
import EMTrackReindex
import EMTrackComponents
import FirstSquareCore as Core
import FirstSquareAt
import SphereReductionDomain

module On (k : ℕ) (X : Pointed₀)
    (section : (x : fst (H X (2 + k))) → Σ[ u ∈ (X →∙ Core.Z k) ]
      ∣ SphereReductionDomain.At.s (suc k) ∘∙ u ∣₂ ≡ x)
    (gap : (x : fst (H X (suc k))) → x ≡ 0ₕ∙ (suc k)) where
  module A = FirstSquareAt.At k
  private module C = EMTrackComponents.At ℤ/2 k X using (module Gap)
  private module M = EMTrackReindex.On k X using (module A; compare)
  private module N = At.D (suc k) using (class; pointed)
  open M.A.D.On X using (Track)
  module For (f : typ X → E (2 + k)) where
    private
      u = section (N.class X f)
    integral : X →∙ A.Z
    integral = fst u
    reduced : typ X → E (2 + k)
    reduced x = A.red (fst integral x)
    Agreement = Track f reduced

    abstract
      same : N.class X reduced ≡ N.class X f
      same = cong (N.class X) (λ i x → Core.red-path k i (fst integral x))
        ∙ N.pointed X (SphereReductionDomain.At.s (suc k) ∘∙ integral) ∙ snd u
      exists : T.∥ Agreement ∥₁
      exists = M.compare f reduced (sym same)

    open C.Gap gap {f} {reduced} exists public using (chosen; agrees)
    abstract
      contract : Agreement → (x : typ X) → A.beta (f x) ≡ pt (Core.Z (suc k))
      contract h x = cong A.beta (h x) ∙ A.null (fst integral x)
