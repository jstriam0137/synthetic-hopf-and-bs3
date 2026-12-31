{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRows where

-- The low equations determine the secondary restrictions. After
-- killing q, r and h the class m lies in ker Sq² and row seven is zero.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H)
open import TowerProbe using (G; v; x; w)
open import TowerProbeEquations using (module C)
import ProbeAdem
open IsGroupHom

private
  module A = ProbeAdem.Top G
  module B = AbGroupStr (snd (H G 62))
  module D = AbGroupStr (snd (H G 63))
  V = ∣ v ∣₂
  X = ∣ x ∣₂
  z₁ = SqRed⁺ 54 6 (SqRed⁺ 52 2 C.y)
  z₃ = SqRed⁺ 52 8 C.y
  z₂₃ = AbGroupStr._+_ (snd (H G 60)) C.z z₃
  u = SqRed⁺ 52 3 C.y
  l = SqRed⁺ 51 4 X

q = SqRed⁺ 52 10 C.y
t = SqRed⁺ 54 8 (SqRed⁺ 52 2 C.y)

abstract
  second : SqRed⁺ 60 2 C.m ≡ SqRed⁺ 55 7 C.h B.+ q
  second = pres· (snd (SqRed⁺Hom {A = G} 60 2)) z₁ z₂₃
    ∙ cong₂ B._+_ (A.on-six V)
      (pres· (snd (SqRed⁺Hom {A = G} 60 2)) C.z z₃
        ∙ cong₂ B._+_ (A.middle X) (A.on-eight V) ∙ B.+IdL _)
    ∙ cong (B._+ q) (sym (pres· (snd (SqRed⁺Hom {A = G} 55 7)) u l
      ∙ cong₂ B._+_ refl (A.on-four X) ∙ B.+IdR _))

  seventh : C.seventh ≡ SqRed⁺ 62 1 t D.+ SqRed⁺ 55 8 C.h
  seventh = cong (D._+ SqRed⁺ 55 8 l) (A.seventh V ∙ D.+Comm _ _)
    ∙ sym (D.+Assoc _ _ _) ∙ cong (SqRed⁺ 62 1 t D.+_) (sym (pres· (snd (SqRed⁺Hom {A = G} 55 8)) u l))

  top : SqRed⁺ 61 2 (SqRed⁺ 60 1 C.z) ≡ 0ₕ∙ 63 → C.a ≡ SqRed⁺ 61 2 ∣ w ∣₂
  top vanish = cong (SqRed⁺ 61 2) (pres· (snd (SqRed⁺Hom {A = G} 60 1)) z₁ z₂₃)
    ∙ pres· (snd (SqRed⁺Hom {A = G} 61 2)) (SqRed⁺ 60 1 z₁) (SqRed⁺ 60 1 z₂₃)
    ∙ cong₂ D._+_ (A.on-six-top V)
      (cong (SqRed⁺ 61 2) (pres· (snd (SqRed⁺Hom {A = G} 60 1)) C.z z₃)
        ∙ pres· (snd (SqRed⁺Hom {A = G} 61 2)) (SqRed⁺ 60 1 C.z) (SqRed⁺ 60 1 z₃)
        ∙ cong₂ D._+_ vanish (A.on-eight-top V) ∙ D.+IdL _)
    ∙ D.+IdR _
