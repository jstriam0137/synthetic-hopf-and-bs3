{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenBinary where

-- The two candidates in the unstable kernel on S⁷ agree as soon
-- as the iterated Hopf product is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν; ν²)
open import MarkedSixth using (sixth-stem)
open import SuspensionComposition using (iterate; module Post; raise)
open import TenthSuspensions using (A; from-ten)
open import ThirteenRelation using (F)
open import ThirteenSeven using (A₇; stabilize; boundary; exact; signed; two)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
import OctonionicSquare as O
import NullHopf as H
import MarkedNullHopf as M
open IsGroupHom

module Q = O.On 19 (Stem.suspend 6 ν² 6)
δν² = Q.bottom
by-ν : GroupHom (A 10) A₇
by-ν = π'∘∙Hom 19 (ν 2)

νσν : fst A₇
νσν = fst by-ν H.s₁₀

private
  module X = GroupStr (snd A₇)
  module C = Chart 1 F (sixth-stem 7)

  opaque
    unsign : (x y : fst A₇) → Period 2 A₇ y → (x ≡ y) ⊎ (x ≡ X.inv y) → x ≡ y
    unsign x y t (inl p) = p
    unsign x y t (inr p) = p ∙ sym (GroupTheory.invUniqueL A₇ {g = y} {h = y}
      (sym (cong (y X.·_) (X.·IdR y)) ∙ t))

    sign : δν² ≡ fst boundary C.generator
    sign = unsign δν² (fst boundary C.generator)
      (send {n = 2} boundary C.generator (C.period C.generator)) signed

    cases : (a : fst F) → (fst boundary a ≡ X.1g) ⊎ (fst boundary a ≡ δν²)
    cases a = let e = fst (sixth-stem 7) in subst Choices (secEq e a)
      (ℤ/2-elim {A = λ i → Choices (fst e i)}
        (inl (cong (fst boundary) (pres1 (snd (sixth-stem 7))) ∙ pres1 (snd boundary)))
        (inr (sym sign)) (invEq e a))
      where
      Choices : fst F → Type₀
      Choices a = (fst boundary a ≡ X.1g) ⊎ (fst boundary a ≡ δν²)

opaque
  kernel : (x : fst A₇) → isInKer stabilize x → T.∥ (x ≡ X.1g) ⊎ (x ≡ δν²) ∥₁
  kernel x p = T.map (λ { (a , t) → subst (λ v → (v ≡ X.1g) ⊎ (v ≡ δν²)) t (cases a) })
    (transport (exact x) p)

  bottom : isInKer stabilize δν²
  bottom = transport (sym (exact δν²)) T.∣ C.generator , sym sign ∣₁

  literal : νσν ≡ ∣ ν 2 ∘∙ (σ 1 ∘∙ ν 12) ∣₂
  literal = cong (fst by-ν) H.at-ten

  killed : isInKer stabilize νσν
  killed = let h = π'∘∙Hom 27 (raise 9 6 8 (ν 2)) in Post.natural 19 9 6 (ν 2) 8 H.s₁₀
    ∙ cong (fst h) (cong (fst (iterate 21 11 6)) (H.stable ∙ M.full)
      ∙ pres1 (snd (iterate 21 11 6))) ∙ pres1 (snd h)

  order : Period 2 A₇ νσν
  order = two νσν killed

  comparison : ¬ (νσν ≡ X.1g) → νσν ≡ δν²
  comparison nz = T.rec (X.is-set _ _) (λ { (inl p) → Empty.rec (nz p) ; (inr q) → q })
    (kernel νσν killed)
