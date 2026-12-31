{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeIntegralWords where

-- A closed class on K(ℤ/2,48) is the Bockstein of an explicit sum
-- of five possible words. The coefficient tests are dual to these
-- admissible words after increasing the leading exponent by one.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeMapDecoder where
  -- A linear combination of specified maps is itself a specified map.
  -- This keeps representatives for the Bockstein primitive, without any
  -- need to select representatives of arbitrary cohomology classes.
  open IsGroupHom

  open import Cubical.Data.List.Base using (List)
  open import TwentyRelativeDomain using (add)
  import ProbeDecoder

  module On (X : Pointed₀) (d : ℕ) (V : AbGroup ℓ-zero) where
    module A = AbGroupStr (snd (H X d))
    module D = ProbeDecoder.At (H X d) (At.red-two X d) using (line; scale)
    Test = AbGroupHom V Scalars
    Entry = (X →∙ K d) × Test

    choose : (X →∙ K d) → Bool → X →∙ K d
    choose f false = const∙ _ _
    choose f true = f

    decode : List Entry → AbGroupHom V (H X d)
    decode [] = trivGroupHom
    decode ((f , c) ∷ xs) = addGroupHom V (H X d) (compGroupHom c (D.line ∣ f ∣₂)) (decode xs)

    represent : List Entry → fst V → X →∙ K d
    represent [] _ = const∙ _ _
    represent ((f , c) ∷ xs) x = add d (choose f (fst c x)) (represent xs x)

    abstract
      reads : (xs : List Entry) (x : fst V) → ∣ represent xs x ∣₂ ≡ fst (decode xs) x
      reads [] x = refl
      reads ((f , c) ∷ xs) x = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d) refl)
        ∙ cong₂ A._+_ (one (fst c x)) (reads xs x)
        where
        one : (b : Bool) → ∣ choose f b ∣₂ ≡ D.scale ∣ f ∣₂ b
        one false = refl
        one true = refl

      skip : (e : Entry) (s : List Entry) {x : fst V} {y : fst (H X d)} →
        fst (snd e) x ≡ false → fst (decode s) x ≡ y → fst (decode (e ∷ s)) x ≡ y
      skip e s p q = cong₂ A._+_ (cong (D.scale ∣ fst e ∣₂) p) q ∙ A.+IdL _

      hit : (e : Entry) (s : List Entry) {x : fst V} →
        fst (snd e) x ≡ true → fst (decode s) x ≡ A.0g → fst (decode (e ∷ s)) x ≡ ∣ fst e ∣₂
      hit e s p q = cong₂ A._+_ (cong (D.scale ∣ fst e ∣₂) p) q ∙ A.+IdR _

open IsGroupHom

open import Cubical.Data.List.Base using (List)
open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
import ProbeFirstContraction as Primitive

module Over (g : Window.Basis.Generate 47 15) (ext : Window.Basis.Extend 47 15) where
  module F = Primitive.WindowMap 47 14 ext
  private module L = F.A

  module V = AbGroupStr (snd (H (K 48) 62))
  module D = ProbeMapDecoder.On (K 48) 62 (H (K 48) 63)
    using (Entry; decode; hit; reads; represent; skip)

  f9x4x2 : K 48 →∙ K 62
  f9x4x2 = (Sq⁺∙ 54 8 ∘∙ (Sq⁺∙ 50 4 ∘∙ (Sq⁺∙ 48 2 ∘∙ (idfun∙ (K 48)))))
  t9x4x2 : Word → Bool
  t9x4x2 (9 ∷ 4 ∷ 2 ∷ []) = true
  t9x4x2 _ = false
  c9x4x2 = F.B.extend ext t9x4x2
  e9x4x2 : D.Entry
  e9x4x2 = f9x4x2 , fst c9x4x2

  f11x3x1 : K 48 →∙ K 62
  f11x3x1 = (Sq⁺∙ 52 10 ∘∙ (Sq⁺∙ 49 3 ∘∙ (Sq⁺∙ 48 1 ∘∙ (idfun∙ (K 48)))))
  t11x3x1 : Word → Bool
  t11x3x1 (11 ∷ 3 ∷ 1 ∷ []) = true
  t11x3x1 _ = false
  c11x3x1 = F.B.extend ext t11x3x1
  e11x3x1 : D.Entry
  e11x3x1 = f11x3x1 , fst c11x3x1

  f11x4 : K 48 →∙ K 62
  f11x4 = (Sq⁺∙ 52 10 ∘∙ (Sq⁺∙ 48 4 ∘∙ (idfun∙ (K 48))))
  t11x4 : Word → Bool
  t11x4 (11 ∷ 4 ∷ []) = true
  t11x4 _ = false
  c11x4 = F.B.extend ext t11x4
  e11x4 : D.Entry
  e11x4 = f11x4 , fst c11x4

  f13x2 : K 48 →∙ K 62
  f13x2 = (Sq⁺∙ 50 12 ∘∙ (Sq⁺∙ 48 2 ∘∙ (idfun∙ (K 48))))
  t13x2 : Word → Bool
  t13x2 (13 ∷ 2 ∷ []) = true
  t13x2 _ = false
  c13x2 = F.B.extend ext t13x2
  e13x2 : D.Entry
  e13x2 = f13x2 , fst c13x2

  f15 : K 48 →∙ K 62
  f15 = (Sq⁺∙ 48 14 ∘∙ (idfun∙ (K 48)))
  t15 : Word → Bool
  t15 (15 ∷ []) = true
  t15 _ = false
  c15 = F.B.extend ext t15
  e15 : D.Entry
  e15 = f15 , fst c15

  es5 : List D.Entry
  es5 = []
  es4 = e15 ∷ es5
  es3 = e13x2 ∷ es4
  es2 = e11x4 ∷ es3
  es1 = e11x3x1 ∷ es2
  es0 = e9x4x2 ∷ es1
  G = D.decode es0

  private
    abstract
      p8x4x2x1 : fst G (F.B.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])) ≡ fst F.m (F.B.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ []))
      p8x4x2x1 = D.skip e9x4x2 es1 {x = F.B.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])} (snd c9x4x2 (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])} (snd c11x3x1 (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])} (snd c11x4 (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])} (snd c13x2 (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])} (snd c15 (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (F.reads (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)

      p9x4x2 : fst G (F.B.point (9 ∷ 4 ∷ 2 ∷ [])) ≡ fst F.m (F.B.point (9 ∷ 4 ∷ 2 ∷ []))
      p9x4x2 = D.hit e9x4x2 es1 {x = F.B.point (9 ∷ 4 ∷ 2 ∷ [])} (snd c9x4x2 (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (9 ∷ 4 ∷ 2 ∷ [])} (snd c11x3x1 (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (9 ∷ 4 ∷ 2 ∷ [])} (snd c11x4 (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (9 ∷ 4 ∷ 2 ∷ [])} (snd c13x2 (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (9 ∷ 4 ∷ 2 ∷ [])} (snd c15 (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (transportRefl ∣ f9x4x2 ∣₂) ∙ L.on-point (8 ∷ 4 ∷ 2 ∷ []) refl
        ∙ sym (F.reads (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)

      p10x4x1 : fst G (F.B.point (10 ∷ 4 ∷ 1 ∷ [])) ≡ fst F.m (F.B.point (10 ∷ 4 ∷ 1 ∷ []))
      p10x4x1 = D.skip e9x4x2 es1 {x = F.B.point (10 ∷ 4 ∷ 1 ∷ [])} (snd c9x4x2 (10 ∷ 4 ∷ 1 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (10 ∷ 4 ∷ 1 ∷ [])} (snd c11x3x1 (10 ∷ 4 ∷ 1 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (10 ∷ 4 ∷ 1 ∷ [])} (snd c11x4 (10 ∷ 4 ∷ 1 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (10 ∷ 4 ∷ 1 ∷ [])} (snd c13x2 (10 ∷ 4 ∷ 1 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (10 ∷ 4 ∷ 1 ∷ [])} (snd c15 (10 ∷ 4 ∷ 1 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (F.reads (10 ∷ 4 ∷ 1 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)

      p10x5 : fst G (F.B.point (10 ∷ 5 ∷ [])) ≡ fst F.m (F.B.point (10 ∷ 5 ∷ []))
      p10x5 = D.skip e9x4x2 es1 {x = F.B.point (10 ∷ 5 ∷ [])} (snd c9x4x2 (10 ∷ 5 ∷ []) ((9 , refl) , (0 , refl) , (4 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (10 ∷ 5 ∷ [])} (snd c11x3x1 (10 ∷ 5 ∷ []) ((9 , refl) , (0 , refl) , (4 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (10 ∷ 5 ∷ [])} (snd c11x4 (10 ∷ 5 ∷ []) ((9 , refl) , (0 , refl) , (4 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (10 ∷ 5 ∷ [])} (snd c13x2 (10 ∷ 5 ∷ []) ((9 , refl) , (0 , refl) , (4 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (10 ∷ 5 ∷ [])} (snd c15 (10 ∷ 5 ∷ []) ((9 , refl) , (0 , refl) , (4 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (F.reads (10 ∷ 5 ∷ []) ((9 , refl) , (0 , refl) , (4 , refl) , tt , tt) refl)

      p11x3x1 : fst G (F.B.point (11 ∷ 3 ∷ 1 ∷ [])) ≡ fst F.m (F.B.point (11 ∷ 3 ∷ 1 ∷ []))
      p11x3x1 = D.skip e9x4x2 es1 {x = F.B.point (11 ∷ 3 ∷ 1 ∷ [])} (snd c9x4x2 (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
          (D.hit e11x3x1 es2 {x = F.B.point (11 ∷ 3 ∷ 1 ∷ [])} (snd c11x3x1 (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (11 ∷ 3 ∷ 1 ∷ [])} (snd c11x4 (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (11 ∷ 3 ∷ 1 ∷ [])} (snd c13x2 (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (11 ∷ 3 ∷ 1 ∷ [])} (snd c15 (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (transportRefl ∣ f11x3x1 ∣₂) ∙ L.on-point (10 ∷ 3 ∷ 1 ∷ []) refl
        ∙ sym (F.reads (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)

      p11x4 : fst G (F.B.point (11 ∷ 4 ∷ [])) ≡ fst F.m (F.B.point (11 ∷ 4 ∷ []))
      p11x4 = D.skip e9x4x2 es1 {x = F.B.point (11 ∷ 4 ∷ [])} (snd c9x4x2 (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (11 ∷ 4 ∷ [])} (snd c11x3x1 (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)
          (D.hit e11x4 es3 {x = F.B.point (11 ∷ 4 ∷ [])} (snd c11x4 (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (11 ∷ 4 ∷ [])} (snd c13x2 (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (11 ∷ 4 ∷ [])} (snd c15 (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (transportRefl ∣ f11x4 ∣₂) ∙ L.on-point (10 ∷ 4 ∷ []) refl
        ∙ sym (F.reads (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)

      p12x2x1 : fst G (F.B.point (12 ∷ 2 ∷ 1 ∷ [])) ≡ fst F.m (F.B.point (12 ∷ 2 ∷ 1 ∷ []))
      p12x2x1 = D.skip e9x4x2 es1 {x = F.B.point (12 ∷ 2 ∷ 1 ∷ [])} (snd c9x4x2 (12 ∷ 2 ∷ 1 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (12 ∷ 2 ∷ 1 ∷ [])} (snd c11x3x1 (12 ∷ 2 ∷ 1 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (12 ∷ 2 ∷ 1 ∷ [])} (snd c11x4 (12 ∷ 2 ∷ 1 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (12 ∷ 2 ∷ 1 ∷ [])} (snd c13x2 (12 ∷ 2 ∷ 1 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (12 ∷ 2 ∷ 1 ∷ [])} (snd c15 (12 ∷ 2 ∷ 1 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (F.reads (12 ∷ 2 ∷ 1 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)

      p12x3 : fst G (F.B.point (12 ∷ 3 ∷ [])) ≡ fst F.m (F.B.point (12 ∷ 3 ∷ []))
      p12x3 = D.skip e9x4x2 es1 {x = F.B.point (12 ∷ 3 ∷ [])} (snd c9x4x2 (12 ∷ 3 ∷ []) ((11 , refl) , (6 , refl) , (2 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (12 ∷ 3 ∷ [])} (snd c11x3x1 (12 ∷ 3 ∷ []) ((11 , refl) , (6 , refl) , (2 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (12 ∷ 3 ∷ [])} (snd c11x4 (12 ∷ 3 ∷ []) ((11 , refl) , (6 , refl) , (2 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (12 ∷ 3 ∷ [])} (snd c13x2 (12 ∷ 3 ∷ []) ((11 , refl) , (6 , refl) , (2 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (12 ∷ 3 ∷ [])} (snd c15 (12 ∷ 3 ∷ []) ((11 , refl) , (6 , refl) , (2 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (F.reads (12 ∷ 3 ∷ []) ((11 , refl) , (6 , refl) , (2 , refl) , tt , tt) refl)

      p13x2 : fst G (F.B.point (13 ∷ 2 ∷ [])) ≡ fst F.m (F.B.point (13 ∷ 2 ∷ []))
      p13x2 = D.skip e9x4x2 es1 {x = F.B.point (13 ∷ 2 ∷ [])} (snd c9x4x2 (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (13 ∷ 2 ∷ [])} (snd c11x3x1 (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (13 ∷ 2 ∷ [])} (snd c11x4 (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)
          (D.hit e13x2 es4 {x = F.B.point (13 ∷ 2 ∷ [])} (snd c13x2 (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (13 ∷ 2 ∷ [])} (snd c15 (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (transportRefl ∣ f13x2 ∣₂) ∙ L.on-point (12 ∷ 2 ∷ []) refl
        ∙ sym (F.reads (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)

      p14x1 : fst G (F.B.point (14 ∷ 1 ∷ [])) ≡ fst F.m (F.B.point (14 ∷ 1 ∷ []))
      p14x1 = D.skip e9x4x2 es1 {x = F.B.point (14 ∷ 1 ∷ [])} (snd c9x4x2 (14 ∷ 1 ∷ []) ((13 , refl) , (12 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (14 ∷ 1 ∷ [])} (snd c11x3x1 (14 ∷ 1 ∷ []) ((13 , refl) , (12 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (14 ∷ 1 ∷ [])} (snd c11x4 (14 ∷ 1 ∷ []) ((13 , refl) , (12 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (14 ∷ 1 ∷ [])} (snd c13x2 (14 ∷ 1 ∷ []) ((13 , refl) , (12 , refl) , (0 , refl) , tt , tt) refl)
          (D.skip e15 es5 {x = F.B.point (14 ∷ 1 ∷ [])} (snd c15 (14 ∷ 1 ∷ []) ((13 , refl) , (12 , refl) , (0 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (F.reads (14 ∷ 1 ∷ []) ((13 , refl) , (12 , refl) , (0 , refl) , tt , tt) refl)

      p15 : fst G (F.B.point (15 ∷ [])) ≡ fst F.m (F.B.point (15 ∷ []))
      p15 = D.skip e9x4x2 es1 {x = F.B.point (15 ∷ [])} (snd c9x4x2 (15 ∷ []) ((14 , refl) , tt , tt) refl)
          (D.skip e11x3x1 es2 {x = F.B.point (15 ∷ [])} (snd c11x3x1 (15 ∷ []) ((14 , refl) , tt , tt) refl)
          (D.skip e11x4 es3 {x = F.B.point (15 ∷ [])} (snd c11x4 (15 ∷ []) ((14 , refl) , tt , tt) refl)
          (D.skip e13x2 es4 {x = F.B.point (15 ∷ [])} (snd c13x2 (15 ∷ []) ((14 , refl) , tt , tt) refl)
          (D.hit e15 es5 {x = F.B.point (15 ∷ [])} (snd c15 (15 ∷ []) ((14 , refl) , tt , tt) refl)
          (refl)))))
        ∙ sym (transportRefl ∣ f15 ∣₂) ∙ L.on-point (14 ∷ []) refl
        ∙ sym (F.reads (15 ∷ []) ((14 , refl) , tt , tt) refl)

      same : (x : fst (H (K 48) 63)) → fst G x ≡ fst F.m x
      same = F.B.all g (λ x → fst G x ≡ fst F.m x) (λ _ → V.is-set _ _)
        (pres1 (snd G) ∙ sym (pres1 (snd F.m)))
        (λ x y a b → pres· (snd G) x y ∙ cong₂ V._+_ a b ∙ sym (pres· (snd F.m) x y))
        (p8x4x2x1 , p9x4x2 , p10x4x1 , p10x5 , p11x3x1 , p11x4 , p12x2x1 , p12x3 , p13x2 , p14x1 , p15 , tt)

  abstract
    representative : (x : fst (H (K 48) 63)) →
      Σ[ f ∈ (K 48 →∙ K 62) ] ∣ f ∣₂ ≡ fst F.m x
    representative x = D.represent es0 x , D.reads es0 x ∙ same x
