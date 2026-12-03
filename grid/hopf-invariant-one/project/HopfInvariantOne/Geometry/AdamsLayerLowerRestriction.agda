{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AdamsLayerLowerRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; splitℕ-≤; ≤-+-cancelˡ; suc-≤-suc)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙; coHomFun∙; coHomHom∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
import HopfInvariantOne.Serre.ConnectedLifting as CL

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room using (Layer)
  module At {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private module F = T.Layer layer using (a; connected; Killed; kills; module S)
    below : (d : ℕ) → d < F.a → (x : coHomRed d ℤ/2 X) → x ≡ 0ₕ∙ d
    below d lt = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt
      (Iso.inv (CL.Sections.evaluation-iso X (suc d) (connected-type-≤ (2 + d) (suc F.a) (suc-≤-suc lt) F.connected)
        (λ x → f .fst x ≡ pt (EM∙ ℤ/2 d)) (λ x → isOfHLevelPath' (suc d) (hLevelEM ℤ/2 d) _ _)) (f .snd))))
    abstract
      kills : (d : ℕ) → d ≤ F.a + w → F.Killed d
      kills d b with splitℕ-≤ F.a d
      ... | inr lt = λ x → cong (coHomFun∙ d F.S.projection) (below d lt x) ∙ IsGroupHom.pres1 (coHomHom∙ d F.S.projection .snd)
      ... | inl (r , p) = subst F.Killed q (F.kills r (≤-+-cancelˡ (subst (_≤ F.a + w) (sym q) b)))
        where
        q : F.a + r ≡ d
        q = +-comm F.a r ∙ p
