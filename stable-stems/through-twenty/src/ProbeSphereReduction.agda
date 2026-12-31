{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeSphereReduction where

-- Transfer a spherical kernel estimate through the relative projection.
-- The integral coordinate contributes no class in degree 60.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere; inhabited)
open import TwentyRelativeDomain using (module I; K)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open ST using (∣_∣₂)
open IsGroupHom

S = S₊∙ 60
Z = K 60
abstract
  point : {X Y : Pointed₀} → isConnected 3 (typ Y) → (f g : X →∙ Y) →
    fst f ≡ fst g → ∣ f ∣₂ ≡ ∣ g ∣₂
  point {X} c f g p = T.rec (ST.squash₂ _ _) (λ u i → ∣ p i , u i ∣₂)
    (inhabited (Cubical.Homotopy.Connected.isConnectedPathP 1 {A = λ i → p i (pt X) ≡ _}
      (isConnectedPath 2 c _ _) (snd f) (snd g)))

module Constant {G H J : Group₀} (p : GroupHom G H) (z : GroupHom G J) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    module C = GroupStr (snd J)
  abstract
    agree : ((x : fst G) → isInKer p x → isInKer z x) →
      (x y : fst G) → fst p x ≡ fst p y → fst z x ≡ fst z y
    agree h x y e = GroupTheory.·CancelR J (C.inv (fst z y))
      (cong (fst z x C.·_) (sym (presinv (snd z) y))
        ∙ sym (pres· (snd z) x (A.inv y))
        ∙ h (x A.· A.inv y) (pres· (snd p) x (A.inv y)
          ∙ cong₂ B._·_ e (presinv (snd p) y) ∙ B.·InvR _)
        ∙ sym (C.·InvR _))

module Over {D X : Pointed₀} (c : isConnected 3 (typ X))
  (r : D →∙ Product∙ X I.Z) (z : D →∙ Z)
  (first : (g : S →∙ D) → ∣ r ∘∙ g ∣₂ ≡ 1π' 60 → ∣ z ∘∙ g ∣₂ ≡ 1π' 60) where
  private
    module A = I.Product X using (B; p)
    p = A.p ∘∙ r
    a = π'∘∙Hom 59 p
    b = π'∘∙Hom 59 z

    pointed : (f : S →∙ A.B) →
      ((x : typ S) → fst f x ≡ pt A.B) → ∣ f ∣₂ ≡ 1π' 60
    pointed f h = point con f (const∙ _ _) (funExt h)
      where
      open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
      con : isConnected 3 (typ A.B)
      con = connected-sigma 3 c (λ _ → isConnectedSubtr 3 61 (isConnectedKn 62))

    zero : (g : S →∙ D) → ∣ p ∘∙ g ∣₂ ≡ 1π' 60 → ∣ z ∘∙ g ∣₂ ≡ 1π' 60
    zero g e = first g (T.rec2 (ST.squash₂ _ _)
      (λ h k → pointed (r ∘∙ g) (λ x i → fst (h i) x , k x i))
      (Iso.fun ST.PathIdTrunc₀Iso e) upper)
      where
      upper = sphere 60 (λ x → snd (fst r (fst g x)) ≡ pt I.Z)
        (λ x → isConnectedPath 61 (isConnectedSubtr 62 2 (isConnectedKn 62)) _ _)

    abstract
      kernel : (x : π' 60 D) → isInKer a x → isInKer b x
      kernel = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) zero

  abstract
    agree : (g h : S →∙ D) → ∣ p ∘∙ g ∣₂ ≡ ∣ p ∘∙ h ∣₂ → ∣ z ∘∙ g ∣₂ ≡ ∣ z ∘∙ h ∣₂
    agree g h = Constant.agree a b kernel ∣ g ∣₂ ∣ h ∣₂
