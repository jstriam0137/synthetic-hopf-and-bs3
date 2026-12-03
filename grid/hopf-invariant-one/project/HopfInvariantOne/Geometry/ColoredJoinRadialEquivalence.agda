{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; invIso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces using (Cone; module Pair)
open import HopfInvariantOne.Geometry.ColoredJoinAttachmentConeExtension using (to-apex)
import HopfInvariantOne.Geometry.ColoredJoinAttachmentConeExtension as Normalize
import HopfInvariantOne.Geometry.CofiberCounit as C

module At {ℓ : Level} {B D : Type ℓ} (bd : B → D) (Y : Pointed ℓ) where
  module F = Pair bd
  module N = Normalize.At bd (λ _ → pt Y)
  Before = C.ConeData bd (Ω Y)
  After = C.ConeData F.enter Y

  module Cell (x : Before) where
    disk : Cone D → typ Y
    disk (inl d) = pt Y
    disk (inr tt) = pt Y
    disk (push d t) = x .fst d t

    trace : (b : F.Boundary) → pt Y ≡ disk (F.enter b)
    trace (inl d) = refl
    trace (inr (inl b)) = refl
    trace (inr (inr tt)) = refl
    trace (inr (push b t)) j = x .snd b j t
    trace (push b t) = refl
  radial : Before → After
  radial x = Cell.disk x , Cell.trace x

  private
    switch : Iso Before N.Reduced
    Iso.fun switch (v , h) = v , (λ b → sym (h b))
    Iso.inv switch (v , h) = v , (λ b → sym (h b))
    Iso.sec switch _ = refl
    Iso.ret switch _ = refl
    center = compIso switch (invIso N.reduce)

    module Move (x : Before) where
      old = Iso.fun center x
      new = radial x
      module Corner (b : B) where
        α = x .snd b
        slide : I → I → I → I → typ Y
        slide t s i j = hcomp
          (λ k → λ { (s = i1) → pt Y
                   ; (t = i0) → α i1 (s ∨ (j ∧ ~ i))
                   ; (i = i0) → α (~ t) (s ∨ j)
                   ; (i = i1) → α ((~ t) ∨ j) s
                   ; (j = i0) → α (~ t) s
                   ; (j = i1) → α ((~ t) ∨ i ∨ k) (s ∨ ~ i) })
          (α ((~ t) ∨ (i ∧ j)) (s ∨ (j ∧ ~ i)))
      move : old ≡ new
      move i .fst d = Cell.disk x (to-apex d (~ i))
      move i .snd (inl d) j = x .fst d (j ∧ ~ i)
      move i .snd (inr (inl b)) j = Corner.slide b i1 i0 i j
      move i .snd (inr (inr tt)) j = pt Y
      move i .snd (inr (push b t)) j = Corner.slide b i1 t i j
      move i .snd (push b t) j = Corner.slide b t i0 i j

  equivalence : Before ≃ After
  equivalence = radial , subst isEquiv (funExt Move.move) (isoToEquiv center .snd)
