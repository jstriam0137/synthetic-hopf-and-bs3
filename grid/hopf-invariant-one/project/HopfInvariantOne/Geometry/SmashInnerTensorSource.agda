{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashInnerTensorSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
import HopfInvariantOne.Geometry.SmashInnerLocalBoundary as Chart
import HopfInvariantOne.Geometry.SmashCofiberRightFactorNaturality as Factor
import HopfInvariantOne.Geometry.SmashCofiberConnecting as Connecting
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Canonical

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module K = Chart.At f g using (module O; module P; collapse)
  module N = Factor.At f g using (module S; module T; relative; smash; natural)
  module C = Change.Construction (N.relative .fst) (N.smash .fst)
    (N.S.equivalence .fst) (N.T.equivalence .fst) (λ x t → N.natural t .fst x)
  module Fin = Canonical.Left f (cofib∙ (g .fst)) using (forward; backward; equivalence; forward-quotient)
  module D = Connecting.Left f (cofib∙ (g .fst)) using (module S; connecting-square)
  e₁ = K.O.first-order
  e₂ = C.cofiberEquiv
  e₃ = Fin.equivalence
  s = ≃∙map e₁
  m = ≃∙map e₂

  tensor : K.P.Target →∙ (Susp∙ (typ A) ⋀∙ cofib∙ (g .fst))
  tensor = Cof.connecting∙ (f .fst) ⋀→∙ idfun∙ (cofib∙ (g .fst))
  back = ≃∙map (invEquiv∙ D.S.equivalence)
  bdy = back ∘∙ tensor
  factor : K.O.First.P → typ (A ⋀∙ cofib∙ (g .fst))
  factor x = N.S.forward .fst (K.collapse x)

  private
    q = Cof.connecting∙ (N.smash .fst)
    r = Cof.connecting∙ (N.relative .fst)
    δ = Cof.connecting∙ K.O.First.attachment
    up = suspFun∙ (N.S.forward .fst)
    across = suspFun∙ K.collapse

    one : bdy ∘∙ Fin.forward ≡ q
    one = ∘∙-assoc back tensor Fin.forward
      ∙ cong (back ∘∙_) (sym D.connecting-square)
      ∙ sym (∘∙-assoc back D.S.forward q)
      ∙ cong (_∘∙ q) (≃∙→ret/sec∙ D.S.equivalence .fst)
      ∙ ∘∙-idʳ q

    two : q ∘∙ m ≡ up ∘∙ r
    two = Cof.connecting-natural∙ (N.relative .fst) (N.smash .fst)
      (N.S.forward .fst) (N.T.forward .fst) (λ x t → N.natural t .fst x)

    three : up ∘∙ across ≡ suspFun∙ factor
    three = sym (ΣPathP (suspFunComp (N.S.forward .fst) K.collapse , rUnit refl))

  Form : (K.O.First.P → typ (A′ ⋀∙ B′)) → Type ℓ
  Form a = Σ[ e ∈ (cofib∙ a ≃∙ K.P.Target) ]
    (bdy ∘∙ ≃∙map e ≡ suspFun∙ factor ∘∙ Cof.connecting∙ a)

  form : Form K.O.First.attachment
  form .fst = compEquiv∙ e₁ (compEquiv∙ e₂ e₃)
  form .snd = sym (∘∙-assoc bdy (Fin.forward ∘∙ m) s)
    ∙ cong (_∘∙ s) (sym (∘∙-assoc bdy Fin.forward m) ∙ cong (_∘∙ m) one ∙ two)
    ∙ ∘∙-assoc up r s ∙ cong (up ∘∙_) K.O.first-connecting
    ∙ sym (∘∙-assoc up across δ) ∙ cong (_∘∙ δ) three

  change : (a : K.O.First.P → typ (A′ ⋀∙ B′)) → ((x : K.O.First.P) → a x ≡ K.O.First.attachment x) → Form a
  change a h = subst Form (sym (funExt h)) form
