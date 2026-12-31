{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IntegralReductionFibre where

-- A binary class has an integral lift if the next integral
-- cohomology vanishes.  Identify the coefficient inclusion by
-- its value on the sphere, independently of any sign choice.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1∙; ΩKn+1→Kn-refl; isConnectedKn)
open import LoopFiberBoundary using (proj; sequence)
import HopfInvariantOne.Geometry.InitialCoordinateParity as Read
import Cubical.Homotopy.Connected
import Cubical.Data.Empty
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfInvariantOne.Serre.FiberEquivalences using (pre-equivalence; post-equivalence; transport-equivalence)
import MarkedFirstLetter
import MappedFibreProjection as M
open import Cubical.Homotopy.Group.Base using (π')
import BinaryBockstein
import SphereReductionDomain
open ST using (∣_∣₂)

same : {X Y : Pointed₀} → X ≃∙ Y → X ≡ Y
same e = ua∙ (fst e) (snd e)

module At (k : ℕ) where
  d = 2 + k
  module A = BinaryBockstein.At (suc k)
  module I = SphereReductionDomain.At (suc k)
  module H = Read.Sphere k
  open I using (s; Z; i)
  K = EM∙ ℤ/2 d

  module On (β : K →∙ coHomK-ptd (suc d)) (e : Z ≃∙ fiber∙ β) where
    private
      abstract
        extends : (f g : Z →∙ K) → f ∘∙ i ≡ g ∘∙ i → f ≡ g
        extends f g e = →∙Homogeneous≡ (isHomogeneousEM d) (funExt (Tr.elim
          (λ x → isOfHLevelPath (2 + d) (hLevelEM ℤ/2 d) _ _) (λ x j → fst (e j) x)))

    j : Z →∙ K
    j = proj β ∘∙ ≃∙map e

    private
      abstract
        no-odd : (u : S₊∙ d →∙ coHomK-ptd (suc d)) → T.∥ u ≡ const∙ _ _ ∥₁
        no-odd u = Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp h ∣ u ∣₂ ∣ const∙ _ _ ∣₂)
          where
          h : isContr (π' d (coHomK-ptd (suc d)))
          h = connected-pi'-contractible {A = coHomK-ptd (suc d)} (suc k)
            (subst (λ h → Cubical.Homotopy.Connected.isConnected h (typ (coHomK-ptd (suc d)))) (+-comm 2 d) (isConnectedKn d))

        nonzero : ¬ (∣ j ∘∙ i ∣₂ ≡ 0ₕ∙ d)
        nonzero v = T.rec Cubical.Data.Empty.isProp⊥ contradict (no-odd (β ∘∙ (s ∘∙ i)))
          where
          contradict : β ∘∙ (s ∘∙ i) ≡ const∙ _ _ → Cubical.Data.Empty.⊥
          contradict h = H.fundamental-nonzero (sym I.reads ∙ sym (cong ∣_∣₂ p) ∙
            T.rec (ST.squash₂ _ _) (λ u →
              cong (λ z → ∣ z ∘∙ r ∣₂) (extends j (const∙ _ _) (u ∙ sym (constantPointed≡ _ refl)))
              ∙ cong ∣_∣₂ (constantPointed≡ _ refl)) (Iso.fun ST.PathIdTrunc₀Iso v))
            where
            data₀ : Σ[ r ∈ (S₊∙ d →∙ Z) ] j ∘∙ r ≡ s ∘∙ i
            data₀ = M.At.factors β e (s ∘∙ i) h
            r : S₊∙ d →∙ Z
            r = fst data₀
            p : j ∘∙ r ≡ s ∘∙ i
            p = snd data₀

    abstract
      reads : T.∥ j ≡ s ∥₁
      reads = T.map (extends j s) (Iso.fun ST.PathIdTrunc₀Iso (MarkedFirstLetter.One.detects k _ _
        nonzero (λ t → H.fundamental-nonzero (sym I.reads ∙ t))))

      kernel : T.∥ Z ≡ fiber∙ s ∥₁
      kernel = T.map (λ r → Kn≃ΩKn+1∙ ∙ same (fst (sequence β))
        ∙ sym (same (pre-equivalence (proj β) e)) ∙ cong fiber∙ r) reads

      lift : {X : Pointed₀} → ((f : X →∙ coHomK-ptd (suc d)) → T.∥ f ≡ const∙ _ _ ∥₁) →
        (b : X →∙ K) → T.∥ Σ[ r ∈ (X →∙ Z) ] s ∘∙ r ≡ b ∥₁
      lift {X} vanish b = T.rec T.squash₁ (λ a → T.map (λ q → make a q) reads) (vanish (β ∘∙ b))
        where
        make : β ∘∙ b ≡ const∙ _ _ → j ≡ s → Σ[ r ∈ (X →∙ Z) ] s ∘∙ r ≡ b
        make a q =
          let r , p = M.At.factors β e b a
          in r , cong (_∘∙ r) (sym q) ∙ p

  private
    m = A.A.A.pow 2
    g = A.coefficient

    down : A.A.L ≃∙ coHomK-ptd (suc d)
    down = isoToEquiv (invIso A.A.e) , ΩKn+1→Kn-refl (suc d)

  open A public using (β)

  abstract
    fibre : Z ≡ fiber∙ β
    fibre = Kn≃ΩKn+1∙ ∙ cong Ω Kn≃ΩKn+1∙ ∙ same (fst (sequence m))
      ∙ same (post-equivalence (proj m) down)
      ∙ sym (same (pre-equivalence (≃∙map down ∘∙ proj m) (invEquiv∙ g)))

  e : Z ≃∙ fiber∙ β
  e = transport-equivalence fibre
  open On β e public
