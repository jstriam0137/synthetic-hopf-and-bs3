{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module RelativeTrackAction where

-- A loop in the observation space acts by translation on the fibre.
-- Above the base point this recovers the loop itself as a fibre map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel; assoc)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂)

module Over {B L : Pointed₀} (q : B →∙ L) (K : Pointed₀)
  (z : typ K → fst q (pt B) ≡ pt L) (zero : z (pt K) ≡ snd q) where
  Y = fiber∙ q
  raw : typ Y → typ K → typ Y
  raw y k = fst y , snd y ∙ (sym (snd q) ∙ z k)

  left : (y : typ Y) → raw y (pt K) ≡ y
  left y i = fst y , (cong (snd y ∙_) (cong (sym (snd q) ∙_) zero ∙ lCancel (snd q))
    ∙ sym (rUnit (snd y))) i

  right : (k : typ K) → raw (pt Y) k ≡ (pt B , z k)
  right k i = pt B , (assoc (snd q) (sym (snd q)) (z k) ∙ cong (_∙ z k) (rCancel (snd q))
    ∙ sym (lUnit (z k))) i

  act : Product∙ Y K →∙ Y
  act = (λ { (y , k) → raw y k }) , left (pt Y)

K₆₀ = EM∙ ℤ/2 60

abstract
  connected : isConnected 61 (typ K₆₀)
  connected = isConnectedEM {G' = ℤ/2} 60

  small : (i : ℕ) → 2 + i < 60 → (a : coHomRed (2 + i) ℤ/2 K₆₀) → a ≡ 0ₕ∙ _
  small i (k , p) = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (2 + i)) (funExt λ x →
      cong (Tr.rec (hLevelEM ℤ/2 (2 + i)) (fst u))
        (isContr→isProp c Tr.∣ x ∣ₕ Tr.∣ pt K₆₀ ∣ₕ) ∙ snd u))
    where
    c : isConnected (4 + i) (typ K₆₀)
    c = isConnectedSubtr (4 + i) k (subst (λ r → isConnected r (typ K₆₀)) (sym (+-suc k (3 + i) ∙ cong suc p)) connected)
