{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryProjection where

-- The unsuspended first coordinate distinguishes the extra class
-- σ₉η₁₆. Every primary term has zero first coordinate.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.FourthStem using (q; chart)
open import HopfLiftDesuspension using (suspend-composite-at)
open import UnstableClient using (quaternionic)
open import EtaKernelTests using (A; module W)
open import EtaTop using (B; top; E₃; post)
import StemSeven.EtaPre as P
import FiveCoextensionSquare
import SevenAlgebra
open IsGroupHom
module U = GroupStr (snd A)
module V = GroupStr (snd B)

Source = π'Gr 13 (S₊∙ 3)
lower : GroupHom A Source
fst lower x = snd (invEq (fst (quaternionic 13)) x)
snd lower = makeIsGroupHom λ x y → cong snd (pres· (snd (invGroupEquiv (quaternionic 13))) x y)

Input = S₊∙ 14 →∙ S₊∙ 6
term : Input → fst A
term v = fst (P.With.At.by v (S₊∙ 4)) W.square

abstract
  on-susp : (x : fst Source) → isInKer top (fst E₃ x)
  on-susp x = cong (fst top) (sym (cong (U._· fst E₃ x) (pres1 (snd post)) ∙ U.·IdL _))
    ∙ cong fst (retEq (fst (quaternionic 13)) (V.1g , x))

  section : (x : fst Source) → fst lower (fst E₃ x) ≡ x
  section x = cong (fst lower) (sym (cong (U._· fst E₃ x) (pres1 (snd post)) ∙ U.·IdL _))
    ∙ cong snd (retEq (fst (quaternionic 13)) (V.1g , x))

  square : (v : Input) → isInKer top (term v)
  square v = FiveCoextensionSquare.Test.kills q chart B
    (compGroupHom (P.With.At.by v (S₊∙ 4)) top) natural (SevenAlgebra.source _)
    where
    natural : (x : π' 6 (S₊∙ 3)) →
      isInKer top (fst (P.With.At.by v (S₊∙ 4)) (fst (suspMapπ'Hom {A = S₊∙ 3} 5) x))
    natural = T.elim (λ _ → isProp→isSet (T.squash₂ _ _)) λ a →
      cong (fst top) (cong T.∣_∣₂ (sym (suspend-composite-at 5 13 a v)))
      ∙ on-susp T.∣ a ∘∙ v ∣₂
