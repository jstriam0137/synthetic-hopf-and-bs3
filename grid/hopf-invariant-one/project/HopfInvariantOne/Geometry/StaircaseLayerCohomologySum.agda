{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseLayerCohomologySum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.Homotopy.EilenbergSteenrod using (module coHomTheory)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (satisfies-ES)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.WedgeProjectionNaturality as W
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Layer
import HopfInvariantOne.Geometry.StaircaseIncidenceSum as Sums
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module Binary {ℓ : Level} (R : AbGroup ℓ) (d : ℕ) (A B : Pointed ℓ) where
  module H (X : Pointed ℓ) = AbGroupStr (coHomRedGr d R X .snd)
  T = A ⋁∙ₗ B
  read = coHomTheory.BinaryWedge (satisfies-ES R) (pos d) {A = A} {B = B}
  left-class = coHomFun∙ {G = R} d (W.left A B)
  right-class = coHomFun∙ {G = R} d (W.right A B)
  private
    l : (x : coHomRed d R A) → read .fst .fst (left-class x) ≡ (x , H.0g B)
    l = ST.elim (λ _ → isOfHLevelPath 2 (isSet× ST.squash₂ ST.squash₂) _ _)
      λ h → ΣPathP (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)
        , cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ _ → h .snd)))
    r : (y : coHomRed d R B) → read .fst .fst (right-class y) ≡ (H.0g A , y)
    r = ST.elim (λ _ → isOfHLevelPath 2 (isSet× ST.squash₂ ST.squash₂) _ _)
      λ h → ΣPathP (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ _ → h .snd))
        , cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl))
  abstract
    assemble : (x : coHomRed d R T) → H._+_ T (left-class (read .fst .fst x .fst))
      (right-class (read .fst .fst x .snd)) ≡ x
    assemble x = isoFunInjective (equivToIso (read .fst)) _ _
      (IsGroupHom.pres· (read .snd) (left-class u) (right-class v)
       ∙ cong₂ (AbGroupStr._+_ (dirProdAb (coHomRedGr d R A) (coHomRedGr d R B) .snd)) (l u) (r v)
       ∙ ΣPathP (H.+IdR A u , H.+IdL B v))
      where
      u : coHomRed d R A
      u = read .fst .fst x .fst
      v : coHomRed d R B
      v = read .fst .fst x .snd

module At {ℓ : Level} (grid : Stair.Grid ℓ) (R : AbGroup ℓ) (d : ℕ) where
  module L = Layer.Construction grid using (module L; module V; selected; project; layer-projection)
  private
    module C = Exact.Functor R d
    module U = LES.Suspension R d
    H : Pointed ℓ → AbGroup ℓ
    H = coHomRedGr d R
    arr : {A B : Pointed ℓ} → A →∙ B → H B .fst → H A .fst
    arr = coHomFun∙ {G = R} d
    X = L.L.WedgeLayers
    component : (n i j : ℕ) → (k : Layer.Slot n) → coHomRed d R (L.selected n i j k) → H (X n i j) .fst
    component n i j k = arr (L.project n i j k)
  coordinates : (n i j : ℕ) → H (X n i j) .fst → (k : Layer.Slot n) → H (L.selected n i j k) .fst
  coordinates zero i j x tt = x
  coordinates (suc n) i j x (left tt) = fst (Binary.read R d (L.V.Cell i (suc (n + j))) (X n (suc i) j) .fst .fst x)
  coordinates (suc n) i j x (right k) = coordinates n (suc i) j (snd (Binary.read R d (L.V.Cell i (suc (n + j))) (X n (suc i) j) .fst .fst x)) k
  private
    sum-cong : ∀ {ℓ'} (A : AbGroup ℓ') (n : ℕ) (u v : Layer.Slot n → A .fst)
      → ((k : Layer.Slot n) → u k ≡ v k) → Sums.Sum.total A n u ≡ Sums.Sum.total A n v
    sum-cong A n u v p = cong (Sums.Sum.total A n) (funExt p)

  reconstruct : (n i j : ℕ) (x : H (X n i j) .fst)
    → Sums.Sum.total (H (X n i j)) n (λ k → component n i j k (coordinates n i j x k)) ≡ x
  reconstruct zero i j x = C.identity _ x
  reconstruct (suc n) i j x = cong (AbGroupStr._+_ (H (X (suc n) i j) .snd) (B.left-class u))
    (sum-cong _ n _ _ (λ k → sym (C.compose r (L.project n (suc i) j k) (values k)))
     ∙ sym (Sums.map-sum hom n (λ k → component n (suc i) j k (values k)))
     ∙ cong (arr r) (reconstruct n (suc i) j v)) ∙ B.assemble x
    where
    A = L.V.Cell i (suc (n + j))
    D = X n (suc i) j
    module B = Binary R d A D
    r = W.right A D
    hom = coHomHom∙ {G = R} d r
    u = B.read .fst .fst x .fst
    v = B.read .fst .fst x .snd
    values = coordinates n (suc i) j v

  module On (n i j : ℕ) where
    layer = cofib∙ (L.V.step n i j .fst)
    private
      e = L.L.equivalence n i j
      forward = ≃∙map e
      backward = ≃∙map (invEquiv∙ e)
    values : H layer .fst → (k : Layer.Slot n) → H (L.selected n i j k) .fst
    values x = coordinates n i j (arr backward x)

    abstract
      layer-sum : (x : H layer .fst) → Sums.Sum.total (H layer) n
        (λ k → arr (L.layer-projection n i j k) (values x k)) ≡ x
      layer-sum x = sum-cong _ n _ _ (λ k → sym (C.compose forward (L.project n i j k) (values x k)))
        ∙ sym (Sums.map-sum (coHomHom∙ {G = R} d forward) n (λ k → component n i j k (values x k)))
        ∙ cong (arr forward) (reconstruct n i j (arr backward x))
        ∙ C.compose forward backward x
        ∙ cong (λ h → arr h x) (≃∙→ret/sec∙ e .fst) ∙ C.identity layer x

    suspended-values : coHomRed (suc d) R (Susp∙ (typ layer)) → (k : Layer.Slot n) →
      coHomRed (suc d) R (Susp∙ (typ (L.selected n i j k)))
    suspended-values x k = U.up .fst (values (U.down .fst x) k)

    abstract
      suspended-sum : (x : coHomRed (suc d) R (Susp∙ (typ layer))) →
        Sums.Sum.total (coHomRedGr (suc d) R (Susp∙ (typ layer))) n
          (λ k → coHomFun∙ (suc d) (suspFun∙ (L.layer-projection n i j k .fst)) (suspended-values x k)) ≡ x
      suspended-sum x = sum-cong _ n _ _ (λ k → U.up-natural (L.layer-projection n i j k) (values y k))
        ∙ sym (Sums.map-sum (U.up {A = layer}) n (λ k → arr (L.layer-projection n i j k) (values y k)))
        ∙ cong (U.up {A = layer} .fst) (layer-sum y) ∙ U.up-down x
        where
        y : coHomRed d R layer
        y = U.down {A = layer} .fst x
