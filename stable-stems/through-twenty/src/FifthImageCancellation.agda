{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthImageCancellation where

-- The cokernel of stabilization from S⁴ inside the image from S⁵
-- has no nontrivial quotient of bounded 2-power exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesResidual using (module Cokernel)
open import SuspensionComposition using (iterate)
open import FourteenthUpper using (from-five)
open import FifthJamesDescent using (C; E; module ModTwo)
open IsGroupHom

from-four = iterate 17 3 12

module Cancel {Z : Group₀} (f : GroupHom C Z)
  (kills : (a : π' 18 (S₊∙ 4)) → isInKer f (fst E a)) where
  private
    module A = GroupStr (snd Z)
    module V = GroupStr (snd C)
    scale = Torsion.scale C (π'-comm 17 {A = S₊∙ 5})
    read : ℕ → GroupHom C Z
    read k = compGroupHom (scale (2 ^ k)) f
    abstract
      half : (k : ℕ) → ((x : fst C) → isInKer (read (suc k)) x) → (x : fst C) → isInKer (read k) x
      half k vanish x = T.rec (A.is-set _ _) (λ { (v , t) → sym t
          ∙ homPresℤ· f (fst E v) (pos (2 ^ k))
          ∙ cong (pos (2 ^ k) ℤ[ Z ]·_) (kills v) ∙ rUnitℤ· Z (pos (2 ^ k)) })
        (ModTwo.descend (read k) (λ v → sym (homPresℤ· f (fst (scale (2 ^ k)) v) (pos 2))
          ∙ cong (fst f) (sym (multiply C v 2 (2 ^ k))) ∙ vanish v) x)

      down : (k : ℕ) → ((x : fst C) → isInKer (read k) x) → (x : fst C) → isInKer f x
      down zero p x = cong (fst f) (sym (V.·IdR x)) ∙ p x
      down (suc k) p = down k (half k p)

  abstract
    cancel : (k : ℕ) → ((x : fst C) → pos (2 ^ k) ℤ[ Z ]· fst f x ≡ A.1g) → (x : fst C) → isInKer f x
    cancel k p = down k (λ x → homPresℤ· f x (pos (2 ^ k)) ∙ p x)

module Obstruction = Cokernel from-four (π'-comm 28 {A = S₊∙ 16})
open Obstruction using (Q; project)

abstract
  bottom : (v : π' 18 (S₊∙ 4)) → isInKer project (fst from-four v)
  bottom v = Obstruction.kills _ T.∣ v , refl ∣₁

  descend : (k : ℕ) →
    ((x : fst C) → pos (2 ^ k) ℤ[ Q ]· fst project (fst from-five x) ≡ GroupStr.1g (snd Q)) →
    (x : fst C) → isInIm from-four (fst from-five x)
  descend k p x = Obstruction.kernel (fst from-five x)
    (Cancel.cancel (compGroupHom from-five project) bottom k p x)
