{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PowerConeCoefficients where

-- The first cohomology group of the cone on multiplication by m
-- identifies with the coefficients whenever m annihilates them.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ-contractSnd)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Gr≅πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isSet-Sn→∙EM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.GroupStructure using (lUnitₖ; rUnitₖ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; GroupIso→GroupEquiv; compGroupEquiv)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (pointedConeMappingIso)
open import LoopDetection using (Killed)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff
import SphereAddition
import TruncationColumn
import PowerLoop
open ST using (∣_∣₂)

module At (n : ℕ) where
  d = 2 + n
  S = S₊∙ d
  private module A = PowerLoop.At n
  open A using (times) renaming (Y to K)
  C : ℕ → Pointed₀
  C k = P.cofib∙ (fst (times k))
  η : S →∙ K
  η = T.∣_∣ₕ , refl
  G = π'Gr (1 + n) K
  private
    module V = GroupStr (snd G)
    module M = SphereAddition.At (1 + n) K (isConnectedSubtr' n 3 (isConnectedKn (1 + n)))
      A.add (lUnitₖ d) (rUnitₖ d)

  abstract
    scalar : (k : ℕ) → ∣ times k ∘∙ η ∣₂ ≡ pos (suc k) ℤ[ G ]· ∣ η ∣₂
    scalar zero = cong ∣_∣₂ (∘∙-idˡ η) ∙ sym (V.·IdR _)
    scalar (suc k) = M.addition η (times k ∘∙ η) (times (suc k) ∘∙ η) (λ _ → refl)
      ∙ cong (∣ η ∣₂ V.·_) (scalar k)

  module With (k : ℕ) (H : AbGroup ℓ-zero) (h : Killed (suc k) (AbGroup→Group H)) where
    E = EM∙ H d
    private
      L = π'Gr (1 + n) E
      module R = TruncationColumn.On S (1 + d) E
      i : (K →∙ E) ≃ (S →∙ E)
      i = R.restrict , R.At.equivalence (hLevelEM H d)
      t : (S →∙ E) ≃ fst L
      t = invEquiv (ST.setTruncIdempotent≃ (isSet-Sn→∙EM H d))
      u : GroupEquiv L (AbGroup→Group H)
      u = compGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr (1 + n) E))
        (Coeff.Coefficients.EM-homotopy-equivalence H n)
      e = compEquiv i t
      Q : (K →∙ E) → Type
      Q a = a ∘∙ times k ≡ const∙ _ _

      abstract
        small : Killed (suc k) L
        small x = invEq (congEquiv (fst u))
          (homPresℤ· (GroupEquiv→GroupHom u) x (pos (suc k))
            ∙ h _ ∙ sym (IsGroupHom.pres1 (snd u)))

        null : (a : K →∙ E) → Q a
        null a = invEq (congEquiv e)
          (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)
            ∙ cong (fst f) (scalar k) ∙ homPresℤ· f ∣ η ∣₂ (pos (suc k)) ∙ small _)
          where
          f : Cubical.Algebra.Group.Morphisms.GroupHom G L
          f = π'∘∙Hom (1 + n) a

        contr : (a : K →∙ E) → isContr (Q a)
        contr a = null a , isOfHLevelRespectEquiv 2 (invEquiv e) (GroupStr.is-set (snd L)) _ _ _
    abstract
      read : (C k →∙ E) ≃ fst H
      read = compEquiv (invEquiv (isoToEquiv (pointedConeMappingIso (times k) E)))
        (compEquiv (Σ-contractSnd contr) (compEquiv e (fst u)))
