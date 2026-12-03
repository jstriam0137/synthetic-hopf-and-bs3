{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelTensorBasis where

-- Genuine tensor-stage basis. A live factor has the two monomial
-- kinds Y^a and X Y^a; an expired factor has just its unit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Sum
import HopfInvariantOne.Algebra.DirectSumEquivalences as Eq
import HopfInvariantOne.Algebra.TensorF2Bases as Tensor
import HopfInvariantOne.Algebra.TensorF2BasisComputation as TensorOn
import HopfInvariantOne.Serre.BorelFactor as F
import HopfInvariantOne.Serre.BorelFiniteTensor as Model

S = Model.S
Free : Type₀ → AbGroup ℓ-zero
Free I = Sum.Construction.Total I (λ _ → S)
basis : ∀ I → I → AbGroupHom S (Free I)
basis I = Sum.Construction.basis I (λ _ → S)
record Based (A : AbGroup ℓ-zero) : Type₁ where
  field
    Ix : Type₀
    elem : Ix → A .fst
    equiv : AbGroupEquiv A (Free Ix)
    computes : ∀ i → equiv .fst .fst (elem i) ≡ basis Ix i .fst true

singleton : Based S
singleton .Based.Ix = Unit
singleton .Based.elem _ = true
singleton .Based.equiv = invGroupEquiv (Eq.Singleton.equivalence S)
singleton .Based.computes tt = refl

module Factor where
  Ix = ℕ × Bool
  module T = Sum.Construction Ix (λ _ → S)
  module A = Sum.Construction ℕ (λ _ → F.C.A)
  module G = AbGroupStr (F.M.Group .snd)
  module K = AbGroupStr (T.Total .snd)
  module Sc = AbGroupStr (S .snd)
  private
    left right : AbGroupHom F.C.A S
    left = fst , makeIsGroupHom (λ _ _ → refl)
    right = snd , makeIsGroupHom (λ _ _ → refl)
    incl : Bool → AbGroupHom S F.C.A
    incl false = (λ x → x , false) , makeIsGroupHom (λ x y → refl)
    incl true = (λ x → false , x) , makeIsGroupHom (λ x y → refl)
    component : ℕ → AbGroupHom F.C.A T.Total
    component a = addGroupHom _ _ (compGroupHom left (T.basis (a , false))) (compGroupHom right (T.basis (a , true)))
    f = UP.⊕HIT→H-hom ℕ A.Carrier A.structure T.Total component
    g = UP.⊕HIT→H-hom Ix T.Carrier T.structure A.Total (λ i → compGroupHom (incl (i .snd)) (F.M.basis (i .fst)))
    round : ∀ x → f .fst (g .fst x) ≡ x
    round = T.hom-agreement T.Total (compGroupHom g f) idGroupHom (λ { (a , false) b →
      cong (K._+_ (T.basis (a , false) .fst b)) (DS.base-neutral (a , true)) ∙ K.+IdR _
      ; (a , true) b → cong (K._+ T.basis (a , true) .fst b) (DS.base-neutral (a , false)) ∙ K.+IdL _ })
    unround : ∀ x → g .fst (f .fst x) ≡ x
    unround = A.hom-agreement F.M.Group (compGroupHom f g) idGroupHom λ a x →
      IsGroupHom.pres· (g .snd) (T.basis (a , false) .fst (x .fst)) (T.basis (a , true) .fst (x .snd))
      ∙ DS.base-add a (x .fst , false) (false , x .snd)
      ∙ cong (F.M.basis a .fst) (ΣPathP (Sc.+IdR (x .fst) , Sc.+IdL (x .snd)))
  live : Based F.M.Group
  live .Based.Ix = Ix
  live .Based.elem (a , b) = F.monomial a b true
  live .Based.equiv = isoToEquiv (iso (f .fst) (g .fst) round unround) , f .snd
  live .Based.computes (a , false) = round (T.basis (a , false) .fst true)
  live .Based.computes (a , true) = round (T.basis (a , true) .fst true)

tensor-basis : ∀ {A B} → Based A → Based B → Based (A ⨂ B)
tensor-basis {A} {B} left right = answer
  where
  module L = Based left
  module R = Based right
  answer : Based (A ⨂ B)
  answer .Based.Ix = L.Ix × R.Ix
  answer .Based.elem (i , j) = L.elem i ⊗ R.elem j
  answer .Based.equiv = Tensor.Construction.equivalence L.Ix R.Ix A B L.equiv R.equiv
  answer .Based.computes (i , j) = TensorOn.Construction.on-pure L.Ix R.Ix A B L.equiv R.equiv
    (L.elem i) (R.elem j) i j (L.computes i) (R.computes j)

point : ∀ t a → Based (Model.Factor t a)
point zero a = Factor.live
point (suc t) zero = singleton
point (suc t) (suc a) = point t a
stage : ∀ t as → Based (Model.Stage t as)
stage t [] = singleton
stage t (a ∷ as) = tensor-basis (point t a) (stage t as)
