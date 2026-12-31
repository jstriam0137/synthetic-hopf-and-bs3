{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarUnstableTransfer where

-- A product with a 2-primary order bound can be computed further
-- down the suspension tower, clearing the complementary factor first.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At {U X Y : Group₀} (c : Comm X)
  (h : GroupHom U X) (post : GroupHom Y X) (rise : GroupHom U Y)
  (raised : (u : fst U) → fst h u ≡ fst post (fst rise u))
  (down : (x : fst Y) → Σ[ u ∈ fst U ] fst rise u ≡ x)
  (n m : ℕ) (order : (u : fst U) → Period (n · m) U u)
  (line : (u : fst U) → Period n U u → Period 2 X (fst h u)) where
  module A = GroupStr (snd X)
  scale = Torsion.scale X c m
  private
    abstract
      bottom : (u : fst U) → Period 2 X (fst scale (fst h u))
      bottom u = cong (pos 2 ℤ[ X ]·_) (sym (homPresℤ· h u (pos m)))
        ∙ line (pos m ℤ[ U ]· u) (sym (multiply U u n m) ∙ order u)

  abstract
    kill : (x : fst Y) → isInKer scale (fst post x A.· fst post x)
    kill x = pres· (snd scale) (fst post x) (fst post x)
      ∙ cong (y A.·_) (sym (A.·IdR y))
      ∙ cong (λ z → pos 2 ℤ[ X ]· fst scale z)
        (sym (raised (fst (down x)) ∙ cong (fst post) (snd (down x))))
      ∙ bottom (fst (down x))
      where
      y : fst X
      y = fst scale (fst post x)
