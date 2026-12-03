{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelSplitComplex where

-- A characteristic-two contraction split onto survivors computes actual
-- ker(d)/im(d). Splittings tensor without any choice of representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Algebra.SplitImageQuotient as Split
import HopfInvariantOne.Comparison.Homology as H

record Retraction (A B : AbGroup ℓ-zero) : Type₀ where
  field
    complex : TC.Contracted A
    read : AbGroupHom A B
    include : AbGroupHom B A
    retract : ∀ x → read .fst (include .fst x) ≡ x
    projected : ∀ x → TC.Contracted.projection complex .fst x ≡ include .fst (read .fst x)

module Homology {A B : AbGroup ℓ-zero} (R : Retraction A B) where
  open Retraction R
  module C = TC.Contracted complex
  private module Ag = AbGroupStr (A .snd)
  private module Bg = AbGroupStr (B .snd)
  private module Tools = GroupTheory (AbGroup→Group A)
  stage : H.ShortComplex ℓ-zero
  stage = record { Incoming = A ; Middle = A ; Outgoing = A ; incoming = C.differential
                 ; outgoing = C.differential ; square-zero = C.differential-squared }
  module Z = H.Construction stage
  private
    d = C.differential .fst
    h = C.homotopy .fst
    i = include .fst
    p = read .fst
    di : ∀ x → d (i x) ≡ Ag.0g
    di x = cong d (sym (cong i (retract x)) ∙ sym (projected (i x)))
      ∙ C.differential-projection (i x)
    pd : ∀ x → p (d x) ≡ Bg.0g
    pd x = sym (retract (p (d x))) ∙ cong p (sym (projected (d x)) ∙ C.projection-differential x)
      ∙ IsGroupHom.pres1 (read .snd)
    cycle-project : AbGroupHom Z.Cycles B
    cycle-project .fst z = p (z .fst)
    cycle-project .snd = makeIsGroupHom (λ x y → IsGroupHom.pres· (read .snd) (x .fst) (y .fst))
    cycle-include : AbGroupHom B Z.Cycles
    cycle-include .fst x = i x , di x
    cycle-include .snd = makeIsGroupHom (λ x y → Z.cycle≡ (IsGroupHom.pres· (include .snd) x y))
    decompose : ∀ z → Z.boundaryHom .fst (h (z .fst)) ≡ Z.Zg._-_ z (cycle-include .fst (cycle-project .fst z))
    decompose (x , closed) = Z.cycle≡
      (sym (Ag.+IdR (d (h x))) ∙ cong (Ag._+_ (d (h x)))
        (sym (cong h closed ∙ IsGroupHom.pres1 (C.homotopy .snd)))
      ∙ C.contraction x ∙ cong (Ag._+_ x) (projected x ∙ Tools.invUniqueR (C.double-zero (i (p x)))))
    module S = Split.Construction A Z.Cycles B Z.boundaryHom cycle-project cycle-include
      (λ z → h (z .fst)) pd retract decompose
  equivalence : AbGroupEquiv Z.Homology B
  equivalence = S.equivalence
  on-class : ∀ z → equivalence .fst .fst (Z.class z) ≡ read .fst (z .fst)
  on-class z = refl

private
  agree : ∀ {A B : AbGroup ℓ-zero} (T : AbGroup ℓ-zero) (f g : AbGroupHom (A ⨂ B) T)
    → (∀ a b → f .fst (a ⊗ b) ≡ g .fst (a ⊗ b)) → ∀ x → f .fst x ≡ g .fst x
  agree T f g basis = ⊗elimProp (λ _ → AbGroupStr.is-set (T .snd) _ _) basis
    (λ x y px py → IsGroupHom.pres· (f .snd) x y ∙ cong₂ (AbGroupStr._+_ (T .snd)) px py
      ∙ sym (IsGroupHom.pres· (g .snd) x y))

module Tensor {A A' B B' : AbGroup ℓ-zero} (L : Retraction A A') (R : Retraction B B') where
  private
    module L = Retraction L
    module R = Retraction R
    module T = TC.Tensor A B L.complex R.complex
    rd = inducedHom⨂ L.read R.read
    inc = inducedHom⨂ L.include R.include
  result : Retraction (A ⨂ B) (A' ⨂ B')
  result .Retraction.complex = T.contracted
  result .Retraction.read = rd
  result .Retraction.include = inc
  result .Retraction.retract = agree (A' ⨂ B') (compGroupHom inc rd) idGroupHom
    (λ a b → cong₂ (_⊗_ {AGr = A'} {BGr = B'}) (L.retract a) (R.retract b))
  result .Retraction.projected = agree (A ⨂ B) T.projection (compGroupHom rd inc)
    (λ a b → cong₂ (_⊗_ {AGr = A} {BGr = B}) (L.projected a) (R.projected b))

module Idle (A : AbGroup ℓ-zero) (twice : ∀ x → AbGroupStr._+_ (A .snd) x x ≡ AbGroupStr.0g (A .snd)) where
  private module G = AbGroupStr (A .snd)
  zero-complex : TC.Contracted A
  zero-complex .TC.Contracted.differential = trivGroupHom
  zero-complex .TC.Contracted.homotopy = trivGroupHom
  zero-complex .TC.Contracted.projection = idGroupHom
  zero-complex .TC.Contracted.double-zero = twice
  zero-complex .TC.Contracted.differential-squared _ = refl
  zero-complex .TC.Contracted.differential-projection _ = refl
  zero-complex .TC.Contracted.projection-differential _ = refl
  zero-complex .TC.Contracted.projection-squared _ = refl
  zero-complex .TC.Contracted.contraction x = G.+IdR _ ∙ sym (twice x)
  result : Retraction A A
  result = record { complex = zero-complex ; read = idGroupHom ; include = idGroupHom
                  ; retract = λ _ → refl ; projected = λ _ → refl }
