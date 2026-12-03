{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FreeRankOne where

-- The actual free module on Unit is linearly equivalent to the ring
-- acting on itself. Restricting scalars along an actual ring map also
-- constructs the augmentation modules needed for free resolutions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Algebra.FreeModule as FM

module Regular (R : Ring ℓ-zero) where
  private module Rs = RingStr (R .snd)

  moduleR : LeftModule R ℓ-zero
  moduleR .fst = R .fst
  moduleR .snd .LeftModuleStr.0m = Rs.0r
  moduleR .snd .LeftModuleStr._+_ = Rs._+_
  moduleR .snd .LeftModuleStr.-_ = Rs.-_
  moduleR .snd .LeftModuleStr._⋆_ = Rs._·_
  moduleR .snd .LeftModuleStr.isLeftModule .IsLeftModule.+IsAbGroup = Rs.+IsAbGroup
  moduleR .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆Assoc r s x = sym (Rs.·Assoc r s x)
  moduleR .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistR+ = Rs.·DistR+
  moduleR .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistL+ = Rs.·DistL+
  moduleR .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆IdL = Rs.·IdL

module Restriction (R S : Ring ℓ-zero) (f : RingHom R S) where
  private
    module Ss = RingStr (S .snd)
    module f = IsRingHom (f .snd)

  moduleS : LeftModule R ℓ-zero
  moduleS .fst = S .fst
  moduleS .snd .LeftModuleStr.0m = Ss.0r
  moduleS .snd .LeftModuleStr._+_ = Ss._+_
  moduleS .snd .LeftModuleStr.-_ = Ss.-_
  moduleS .snd .LeftModuleStr._⋆_ r x = Ss._·_ (f .fst r) x
  moduleS .snd .LeftModuleStr.isLeftModule .IsLeftModule.+IsAbGroup = Ss.+IsAbGroup
  moduleS .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆Assoc r s x =
    cong (Ss._· x) (f.pres· r s) ∙ sym (Ss.·Assoc (f .fst r) (f .fst s) x)
  moduleS .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistR+ r = Ss.·DistR+ (f .fst r)
  moduleS .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistL+ r s x =
    cong (Ss._· x) (f.pres+ r s) ∙ Ss.·DistL+ (f .fst r) (f .fst s) x
  moduleS .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆IdL x =
    cong (Ss._· x) f.pres1 ∙ Ss.·IdL x

  linear : LeftModuleHom (Regular.moduleR R) moduleS
  linear = FM.Maps.fromAdditive R (f .fst , makeIsGroupHom f.pres+) f.pres·

module Construction (R : Ring ℓ-zero) where
  private
    module Rs = RingStr (R .snd)
    module F = FM.Construction R Unit

  Free : LeftModule R ℓ-zero
  Free = F.Free

  RegularModule : LeftModule R ℓ-zero
  RegularModule = Regular.moduleR R

  encode : LeftModuleHom RegularModule Free
  encode = FM.Maps.fromAdditive R (F.inclusion tt) (λ r x → refl)

  decode : LeftModuleHom Free RegularModule
  decode = F.extend RegularModule (λ _ → Rs.1r)

  decode-encode : (r : R .fst) → decode .fst (encode .fst r) ≡ r
  decode-encode r = Rs.·IdR r

  encode-decode : (x : Free .fst) → encode .fst (decode .fst x) ≡ x
  encode-decode = F.hom-agreement Free (compLeftModuleHom decode encode) (idLeftModuleHom Free)
    (λ { tt → cong (encode .fst) (F.extend-on-generator RegularModule (λ _ → Rs.1r) tt) })

  equivalence : LeftModuleEquiv Free RegularModule
  equivalence .fst = isoToEquiv (iso (decode .fst) (encode .fst) decode-encode encode-decode)
  equivalence .snd = decode .snd
