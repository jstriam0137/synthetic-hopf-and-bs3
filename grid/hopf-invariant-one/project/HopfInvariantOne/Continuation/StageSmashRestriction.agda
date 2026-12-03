{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StageSmashRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; suc-≤-suc; splitℕ-≤; ≤-+-cancelˡ)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Columns
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
open import HopfInvariantOne.Geometry.CoefficientTrivialization using (module MapsToTruncated)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Continuation.BoundedSmashRestriction as Ghost

module At (b w : ℕ) (fits : w ≤ b) (h : ℕ) (Y : Pointed₀)
  (layer : Stages.Window.Layer b w fits h Y) where
  private module L = Stages.Window.Layer {base = b} {w = w} {room = fits} layer
  upper = L.a + w
  clear : (q : ℕ) → q ≤ upper → Kills L.S.projection q
  clear q bound with splitℕ-≤ L.a q
  ... | Sum.inl (r , qr) = subst (Kills L.S.projection) eq (L.kills r
    (≤-+-cancelˡ {k = L.a} (subst (_≤ upper) (sym eq) bound)))
    where eq = +-comm L.a r ∙ qr
  ... | Sum.inr small = ST.elim (λ _ → ST.isSetPathImplicit) (λ f →
    cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM q) (funExt λ y → N.homotopy f (L.S.projection .fst y))))
    where
    module N = MapsToTruncated.Nullhomotopy (suc q) Y
      (connected-type-≤ (2 + q) (suc L.a) (suc-≤-suc small) L.connected) (EM∙ ℤ/2 q) (hLevelEM ℤ/2 q)

  module Into (X : Pointed₀) (lo width : ℕ) (conn : isConnected (2 + lo) (typ X))
    (range : width ≤ upper) where
    kills : PT.∥ Columns.Columns (typ Y) width ∥₁ →
      Kills (idfun∙ X ⋀→∙ L.S.projection) (lo + suc width)
    kills bases u = PT.rec (ST.squash₂ _ _) (λ basis →
      Ghost.On.At.kills L.S.projection X lo width conn basis (λ q le → clear q (≤-trans le range)) u) bases
