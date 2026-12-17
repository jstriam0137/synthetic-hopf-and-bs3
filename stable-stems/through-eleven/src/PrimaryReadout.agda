{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryReadout where

-- Fix any v with E³v = η₉σ₁₀. The remaining test for survival on S⁵
-- has just two possible obstructions, differing by d ε₆.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import PrimaryProjection using (Source)
open import PrimaryImage using (V; primary; E₆; E²; image; killed)
open import PrimaryCosets using (Lifts; compare; from-five)
open import PrimaryEpsilon using (b; E₅; ε₅; ε₆)
open import MuClassification using (Candidate)
open import LowClassification using (thirteen-five)
import PrimaryEpsilon
import JamesTest
import StemSeven.RimRunJames as Pairs
import EtaTwoSurvival
import BinaryCosets
import PrimaryBoundary
import FiveClassification
open IsGroupHom

private
  module A = GroupStr (snd Source)
  module B = GroupStr (snd V)

  abstract
    same : (u v : fst V) → fst E₆ u ≡ fst E₆ v → fst primary u ≡ fst primary v
    same u v p = cong (fst (compGroupHom (Cubical.Homotopy.Group.Base.π'∘∙Hom 14
      PrimaryBoundary.W.w) PrimaryProjection.lower)) p

module At (c : Candidate) (u : fst V) (r : Lifts u) where
  module Mark = EtaTwoSurvival.At c
  open Mark using (z)
  Survives = ¬ (isInKer E² z)

  private
    abstract
      misses : (w : fst (π'Gr 12 (S₊∙ 5))) → ¬ (fst primary (fst E₅ w) ≡ z)
      misses w q = T.rec Empty.isProp⊥ (λ { (h , p) → PrimaryEpsilon.On.misses h p c w q }) Pairs.extension

  module C = BinaryCosets.Test thirteen-five E₅ E₆ primary E² same killed z
    (image z Mark.twice) misses u
  open C public using (x; y; Alternatives)

  abstract
    criterion : isInKer E² z ≡ T.∥ Alternatives ∥₁
    criterion = C.criterion (compare u r)

  module Detect (h : JamesTest.James) (p : JamesTest.Agreement h) where
    module J = PrimaryEpsilon.On h p
    module D = C.Detect J.H b J.value (J.killed c)
    open D public using (Enough)
    private module G = GroupStr (snd (π'Gr 13 (S₊∙ 5)))
    abstract
      survives : Enough → Survives
      survives = D.survives (compare u r)
        (cong (b G.·_) (sym (G.·IdR b)) ∙ FiveClassification.exponent b)
