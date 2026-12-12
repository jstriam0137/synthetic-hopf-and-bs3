{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.DegreeTwoKernel where

-- Attaching the original eight-cell after a putative degree-two
-- cell adds no two-torsion to the kernel of restriction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; ·lCancel; _·_)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.SeventhFactor as Top
import StemSeven.SeventhBoundary as Bound
import StemSeven.ConeFactor as F
import StemSeven.NineRunLift as Cell
import StemSeven.ConeBoundary as D

import StemSeven.DegreeTwoCell as Two

module On (e : Enhanced) (y : S₊ 7 → Cell.On.X₇ e) (d : Two.Twice (collapse ∘ y)) where
  open Enhanced e using (a₇)
  open Two.On e y d using (C; restrict)
  w = inc y ∘ a₇
  Y = P.cofib w
  G = coHomGr 8 Y
  private
    module K = Bound.At w
    δ = K.D.δ
    abstract
      torsion-free : (x : fst Two.U.H) → pos 2 ℤ[ G ]· fst δ x ≡ 0ₕ 8 → x ≡ 0ₕ 7
      torsion-free x p = T.rec (ST.squash₂ _ _) (λ { (g , q) →
        Two.faithful x (sym q ∙ cong (coHomFun 7 a₇) (restrict g)) })
        (K.D.exact _ (homPresℤ· δ x (pos 2) ∙ p))
  abstract
    detect : (x : coHom 8 Y) → pos 2 ℤ[ G ]· x ≡ 0ₕ 8 →
      coHomFun 8 (inc w) x ≡ 0ₕ 8 → x ≡ 0ₕ 8
    detect x p q = T.rec (ST.squash₂ _ _) (λ { (u , v) →
      sym v ∙ cong (fst δ) (torsion-free u (cong (pos 2 ℤ[ G ]·_) v ∙ p))
        ∙ IsGroupHom.pres1 (snd δ) }) (K.lift-class x q)

  old : Cell.On.X₈ e → Y
  old (P.inl tt) = P.inl tt
  old (P.inr x) = P.inr (P.inr x)
  old (P.push u i) = P.push u i
