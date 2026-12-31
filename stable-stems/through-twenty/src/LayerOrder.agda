{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LayerOrder where

-- Read π on a finite product of mod-two Eilenberg–Mac Lane
-- spaces. The rank check examines the actual list of degrees.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)

private module BinaryCapacity where
  -- An upper bound from any finite system of separating binary tests.
  -- Tests known to vanish do not contribute a factor of two.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Bool.Base using (Bool; false; true)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import BinarySeparation using (Coordinates; Bit; bit; point; include)
  open IsGroupHom

  factor : Bool → ℕ → ℕ
  factor true n = 2 · n
  factor false n = n

  capacity : {l : ℕ} → (Fin l → Bool) → ℕ
  capacity {zero} a = 1
  capacity {suc l} a = factor (a fzero) (capacity (a ∘ fsuc))

  Detects : {l : ℕ} {G : Group₀} → (Fin l → GroupHom G Bit) → Type
  Detects {l} {G} q = (x : fst G) → ((i : Fin l) → isInKer (q i) x) → x ≡ GroupStr.1g (snd G)

  Inactive : {l : ℕ} {G : Group₀} → (Fin l → Bool) → (Fin l → GroupHom G Bit) → Type
  Inactive {l} {G} a q = (i : Fin l) → a i ≡ false → (x : fst G) → isInKer (q i) x

  private
    tail : {l : ℕ} {P : Fin (suc l) → Type} → P fzero → ((i : Fin l) → P (fsuc i)) →
      (i : Fin (suc l)) → P i
    tail p t (zero , tt) = p
    tail p t (suc i , h) = t (i , h)

  abstract
    measure : {l : ℕ} {G : Group₀} (a : Fin l → Bool) (q : Fin l → GroupHom G Bit) →
      Inactive a q → Detects q → Coordinates (capacity a) G
    measure {zero} a q off det = point (λ x y → det x (λ ()) ∙ sym (det y (λ ())))
    measure {suc l} {G} a q off det = decide (a fzero) refl
      where
      p : GroupHom G Bit
      p = q fzero
      H : Group₀
      H = kerGroup p
      r : Fin l → GroupHom H Bit
      r i = compGroupHom (include p) (q (fsuc i))

      detect : Detects r
      detect x h = kerGroup≡ p (det (fst x) (tail {P = λ j → isInKer (q j) (fst x)} (snd x) h))

      decide : (b : Bool) → a fzero ≡ b → Coordinates (factor b (capacity (a ∘ fsuc))) G
      decide false e = measure {l} (a ∘ fsuc) (q ∘ fsuc) (off ∘ fsuc)
        (λ x h → det x (tail {P = λ j → isInKer (q j) x} (off fzero e x) h))
      decide true e = bit {n = capacity (a ∘ fsuc)} p
        (measure {l} (a ∘ fsuc) r (λ i t x → off (fsuc i) t (fst x)) detect)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Bool.Base using (Bool; false; true; Bool→Type)
open import Cubical.Data.Nat using (ℕ; suc; zero; _≡ᵇ_; ≡→≡ᵇ; injSuc; discreteℕ)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Relation.Nullary using (yes; no; Dec)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
open import BinaryTowerLES using (V)
open import FreeSteenrodLayer using (module Layer)
open import SteenrodChains using (Profile)
open import BinarySeparation using (Bit; Coordinates)
open BinaryCapacity using (capacity; Detects; Inactive; measure)
open IsGroupHom

private
  module OrderTwo (G : Group₀) (e : Iso (fst G) (Fin 2))
      (t : Iso.fun e (GroupStr.1g (snd G)) ≡ fzero) where
    module A = GroupStr (snd G)
    module B = GroupStr (snd Bit)
    f = Iso.fun e

    same : (x y : fst G) → f x ≡ fone → f y ≡ fone → f (x A.· y) ≡ fzero
    same x y p q = finish (f (x A.· y)) refl
      where
      finish : (i : Fin 2) → f (x A.· y) ≡ i → i ≡ fzero
      finish (0 , tt) u = refl
      finish (1 , tt) u = sym q ∙ cong f (GroupTheory.·CancelL G x
        (isoFunInjective e _ _ (u ∙ sym p) ∙ sym (A.·IdR _))) ∙ t

    law : (x y : fst G) (i j : Fin 2) → f x ≡ i → f y ≡ j → f (x A.· y) ≡ i B.· j
    law x y (0 , tt) j p q = cong f (cong (A._· y) (isoFunInjective e x _ (p ∙ sym t))
      ∙ A.·IdL _) ∙ q ∙ sym (B.·IdL _)
    law x y (1 , tt) (0 , tt) p q = cong f (cong (x A.·_) (isoFunInjective e y _ (q ∙ sym t))
      ∙ A.·IdR _) ∙ p ∙ sym (B.·IdR _)
    law x y (1 , tt) (1 , tt) p q = same x y p q

    map : GroupHom G Bit
    map = f , makeIsGroupHom (λ x y → law x y (f x) (f y) refl refl)
    mono : isInjective map
    mono x u = isoFunInjective e x _ (u ∙ sym t)

  factor : ℕ → ℕ → Group₀
  factor k m = V k (EM∙ ℤ/2 (suc m))

  exact : (k : ℕ) → Σ[ u ∈ GroupHom (factor k k) Bit ] isInjective u
  exact k = Read.map , Read.mono
    where
    module S = Sphere.Top (suc k)
    module Read = OrderTwo (factor k k) S.coordinate S.read-zero

  project : (k m : ℕ) → Dec (m ≡ k) → Σ[ u ∈ GroupHom (factor k m) Bit ] isInjective u
  project k m (yes p) = subst (λ i → Σ[ u ∈ GroupHom (factor k i) Bit ] isInjective u)
    (sym p) (exact k)
  project k m (no p) = trivGroupHom , λ x _ → Initial.Initial.other-degree k m
    (λ t → p (injSuc t)) x

module At (P : Profile) (b k : ℕ) where
  private
    module E = Layer P b using (L; coordinates; Idx; at; m)
    G = V k E.L
    marker : (i : E.Idx) → Σ[ u ∈ GroupHom (factor k (E.m i)) Bit ] isInjective u
    marker i = project k (E.m i) (discreteℕ (E.m i) k)
    select : E.Idx → Bool
    select i = E.m i ≡ᵇ k

    code : E.Idx → GroupHom G Bit
    code i = compGroupHom (π'∘∙Hom k (E.at i)) (fst (marker i))

    abstract
      off : Inactive select code
      off i p x = cong (fst (fst (marker i)))
          (Initial.Initial.other-degree k (E.m i)
            (λ t → subst Bool→Type p (≡→≡ᵇ (injSuc t))) (fst (π'∘∙Hom k (E.at i)) x))
        ∙ pres1 (snd (fst (marker i)))

      detect : Detects code
      detect = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u h →
        cong ST.∣_∣₂ (sym (∘∙-idʳ u)) ∙ T.rec (ST.squash₂ _ _) (cong ST.∣_∣₂)
          (Lift.Coordinates.merely-null {L = E.coordinates} E.at u
            (λ i → snd (marker i) _ (h i)))

  size = capacity select
  abstract
    bound : Coordinates size G
    bound = measure select code off detect
