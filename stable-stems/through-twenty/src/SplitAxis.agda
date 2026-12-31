{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SplitAxis where

-- Changing coordinates in an exact splitting retains both the kernel
-- representatives and the prescribed quotient projection.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StemSeven.TorsionTransfer using (Comm)
open import SplitThroughKernel using (module Split)
open IsGroupHom

module At {K A B X Y : Group₀} (comm : Comm A)
  (i : GroupHom K A) (p : GroupHom A B) (s : GroupHom B A)
  (mono : isInjective i) (zero : (x : fst K) → isInKer p (fst i x))
  (lift : (x : fst A) → isInKer p x → isInIm i x)
  (section : (y : fst B) → fst p (fst s y) ≡ y)
  (a : GroupEquiv X K) (b : GroupEquiv Y B) where

  private
    module S = Split comm i p s (isInjective→isMono i mono) zero lift section
    module U = GroupStr (snd A)
    module V = GroupStr (snd B)

  chart : GroupEquiv (DirProd X Y) A
  chart = compGroupEquiv (GroupEquivDirProd a b) S.chart

  abstract
    kernel : (x : fst X) → fst (fst chart) (x , GroupStr.1g (snd Y)) ≡ fst i (fst (fst a) x)
    kernel x = cong (fst i (fst (fst a) x) U.·_)
      (cong (fst s) (pres1 (snd b)) ∙ pres1 (snd s)) ∙ U.·IdR _

    projects : (x : fst X) (y : fst Y) → fst p (fst (fst chart) (x , y)) ≡ fst (fst b) y
    projects x y = pres· (snd p) (fst i (fst (fst a) x)) (fst s (fst (fst b) y))
      ∙ cong₂ V._·_ (zero (fst (fst a) x)) (section (fst (fst b) y)) ∙ V.·IdL _
