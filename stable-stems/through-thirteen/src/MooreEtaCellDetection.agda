{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEtaCellDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.Data.Fin.Base using (fzero≠fone)
import Cubical.Data.Sum.Base as Sum
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import MuClassification using (C₂)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import MooreEta using (H)
open import MooreDetector using (test; section; normalized; iε; iση; sigma; on-axis)
open import MooreLiftChoice using (split)
open import MooreEtaCell
open IsGroupHom


private
  module D = GroupStr (snd C₂)
  o : fst C₂
  o = 0 , tt

-- The surviving involution cannot be detected by any additive binary
-- invariant on the whole group. A mod-four invariant with the expected
-- value on Vν would instead separate the two normalized lifts.
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
open import MooreEtaCellDouble using (root; shift; twice; live)
import MooreNormalized as N
import NineDetector as ND

abstract
  invisible : (d : GroupHom Target C₂) → isInKer d shift
  invisible d = cong (fst d) (sym twice) ∙ homPresℤ· d root (pos 2)
    ∙ ℤ/2-elim {A = λ k → pos 2 ℤ[ C₂ ]· k ≡ D.1g} refl refl (fst d root)

C₄ = ℤGroup/ 4

private
  module U = GroupStr (snd C₄)
  high : fst C₄ → fst C₂
  high (0 , _) = o
  high (1 , _) = o
  high (2 , _) = 1 , tt
  high (3 , _) = 1 , tt
  high (suc (suc (suc (suc _))) , ())

  flip : (x : fst C₄) → ¬ (high x ≡ high (x U.· (2 , tt)))
  flip (0 , _) = fzero≠fone
  flip (1 , _) = fzero≠fone
  flip (2 , _) p = fzero≠fone (sym p)
  flip (3 , _) p = fzero≠fone (sym p)
  flip (suc (suc (suc (suc _))) , ())

module Quaternary (d : GroupHom Target C₄) (hit : pos 2 ℤ[ C₄ ]· fst d root ≡ (2 , tt)) where
  private
    test₄ = compGroupHom forget d
    tag : N.Normalized → fst C₂
    tag x = high (fst test₄ (N.value x))

    abstract
      separates : N.Separates tag
      separates x y h p = flip (fst test₄ (N.value x)) (p ∙ cong high (cong (fst test₄) h
        ∙ pres· (snd test₄) (N.value x) iε
        ∙ cong (fst test₄ (N.value x) U.·_) (cong (fst d) (sym twice)
          ∙ homPresℤ· d root (pos 2) ∙ hit)))

  complement : ND.Choice
  complement = N.Select.complement tag separates
