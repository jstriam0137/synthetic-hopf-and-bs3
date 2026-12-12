{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TruncationComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedFunSubtr; module elim)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; BijectionIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)

-- Cubical h-level 18 is ordinary 16-truncation.
unit₉ : S₊∙ 9 →∙ Tr.hLevelTrunc∙ 18 (S₊∙ 9)
unit₉ = Tr.∣_∣ₕ , refl

private
  connected : isConnectedFun 18 (fst unit₉)
  connected = elim.isConnectedPrecompose (fst unit₉) 18
    (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl)

  at-sixteen : {A B : Pointed₀} (f : A →∙ B) → isConnectedFun 18 (fst f)
    → GroupEquiv (π'Gr 15 A) (π'Gr 15 B)
  at-sixteen {A} {B} f c = BijectionIsoToGroupEquiv bij
    where
    bij : BijectionIso (π'Gr 15 A) (π'Gr 15 B)
    BijectionIso.fun bij = π'∘∙Hom {A = A} {B = B} 15 f
    BijectionIso.inj bij = post-injective {A = A} {B = B} 15 f c
    BijectionIso.surj bij = post-surjective {A = A} {B = B} 15 f
      (isConnectedFunSubtr 17 1 (fst f) c)

comparison : GroupEquiv (π'Gr 15 (S₊∙ 9)) (π'Gr 15 (Tr.hLevelTrunc∙ 18 (S₊∙ 9)))
comparison = at-sixteen {A = S₊∙ 9} {B = Tr.hLevelTrunc∙ 18 (S₊∙ 9)} unit₉ connected

on-representative : (f : S₊∙ 16 →∙ S₊∙ 9) →
  fst (fst comparison) ST.∣ f ∣₂ ≡ ST.∣ unit₉ ∘∙ f ∣₂
on-representative f = refl
