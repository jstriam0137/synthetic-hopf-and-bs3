{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BottomTen where

-- A map S¹⁰ → S⁹ takes at most two values on π₁₇. Move a scalar
-- from the seventh stem to the first, using that each right factor
-- desuspends. The cyclic chart need not mark a particular Hopf map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; source-bound)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import StableStems.SeventhRange using (seventh-stem)
open import LowProducts using (module StableRight)

private
  F = π'Gr 9 (S₊∙ 9)
  G = π'Gr 16 (S₊∙ 10)
  H = π'Gr 16 (S₊∙ 9)

  apply : fst G → fst F → fst H
  apply x a = ST.rec ST.squash₂ (λ g → fst (StableRight.precompose 7 1 g (S₊∙ 9)) a) x

  module On (f : S₊∙ 10 →∙ S₊∙ 9) (e : GroupEquiv (ℤGroup/ 240) G) where
    module C = Chart 239 G e
    post = π'∘∙Hom 16 f
    column = apply C.generator

    abstract
      move : (n : ℕ) (x : fst G) →
        fst post (pos n ℤ[ G ]· x) ≡ apply x (pos n ℤ[ F ]· ∣ f ∣₂)
      move n = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        homPresℤ· post ∣ g ∣₂ (pos n)
        ∙ sym (homPresℤ· (StableRight.precompose 7 1 g (S₊∙ 9)) ∣ f ∣₂ (pos n))

      factor : (x : fst G) → PT.∥ Σ[ a ∈ fst F ] column a ≡ fst post x ∥₁
      factor x = PT.∣ pos n ℤ[ F ]· ∣ f ∣₂ ,
        sym (move n C.generator) ∙ cong (fst post) (C.generates x) ∣₁
        where
        n : ℕ
        n = fst (invEq (fst e) x)

    bound : ImageBound 2 (fst post)
    bound = image-via (fst post) column factor
      (source-bound column (Chart.bound 1 F (first 6)))

abstract
  bound : (f : S₊∙ 10 →∙ S₊∙ 9) → ImageBound 2 (fst (π'∘∙Hom 16 f))
  bound f = On.bound f (seventh-stem 1)

  twice : (f : S₊∙ 10 →∙ S₊∙ 9) (x : fst G) →
    pos 2 ℤ[ H ]· fst (π'∘∙Hom 16 f) x ≡ 1π' 17
  twice f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    let pre = StableRight.precompose 7 1 g (S₊∙ 9) in
    sym (homPresℤ· pre ∣ f ∣₂ (pos 2))
    ∙ cong (fst pre) (Chart.period 1 F (first 6) ∣ f ∣₂)
    ∙ IsGroupHom.pres1 (snd pre)
